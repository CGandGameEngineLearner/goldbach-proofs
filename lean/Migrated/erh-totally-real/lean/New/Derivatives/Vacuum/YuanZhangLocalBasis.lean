import Lib.CM.Colmez.LieLatticeLocalBasis
import New.Derivatives.Vacuum.YuanZhangStageCyclicIndex

/-!
# Local-basis reduction isomorphism of the Lie lattice & base-change of `h_cyc`

Connects `erh-14`'s `New.Arakelov.exists_local_basis_lieLattice` directly to `erh-15`'s
`ERH.MarkedCotangent.HasSeparatingRowsAt` and proves unconditional base-change and rescaling
invariance of `h_cyc`:

* `New.Arakelov.chartChange_mulVec`: change of chart intertwines the Lie-chart action matrices
  `m a` and `m' a`.
* `New.Arakelov.exists_lieLatticeQuot_equiv_of_smooth`: from `exists_local_basis_lieLattice` and
  `lieLattice_mulVec_mem`, builds an explicit `(𝓞 K ⧸ Q)`-linear equivalence
  `(lieLattice A z ⧸ Q • ⊤) ≃ₗ[𝓞 K ⧸ Q] (Fin n → 𝓞 K ⧸ Q)` at every maximal ideal `Q`, carrying
  the Lie action to canonical reduced chart matrices `M_Q : O → Matrix (Fin n) (Fin n) (𝓞 K ⧸ Q)`.
* `ERH.MarkedCotangent.hasSeparatingRowsAt_of_localBasis_rows`: discharges `HasSeparatingRowsAt`
  (including `θ`, `h_equiv`, and `h_li` automatically) from Raynaud's separating eigen-rows on
  the reduced action matrices `M_Q`.
* `ERH.MarkedCotangent.h_cyc_baseChange` & `ERH.MarkedCotangent.h_cyc_scale`: `h_cyc` transfers
  unconditionally along any number-field base change `K ≤ T` and any nonzero coordinate rescaling
  `c ↦ β * c`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField Matrix

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A]

/-- Change of chart intertwines the Lie-chart action matrices `m a` and `m' a`. -/
theorem chartChange_mulVec {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {V W : A.left.Opens} {z : ι → Γ(A.left, V)} {w : ι' → Γ(A.left, W)}
    {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
    (hz : IsLieChart A (genericBase K) V z m) (hw : IsLieChart A (genericBase K) W w m')
    (a : O) (c : ι → K) :
    chartChange w hz (genDualBase_eq K) ((m a).mulVec c) =
      (m' a).mulVec (chartChange w hz (genDualBase_eq K) c) := by
  have hinf := isInfinitesimal_tangentOf hz (genDualBase_eq K) c
  have h_act_eq : tangentOf hz (genDualBase_eq K) ((m a).mulVec c) =
      a • tangentOf hz (genDualBase_eq K) c := by
    refine (existsUnique_tangent hz (genDualBase_eq K) ((m a).mulVec c)).unique
      ⟨isInfinitesimal_tangentOf hz (genDualBase_eq K) _,
        snd_tangentCoords_tangentOf hz (genDualBase_eq K) _⟩
      ⟨hinf.smul a, fun i ↦ ?_⟩
    rw [hz.tangentCoords_smul (genDualBase_eq K) hinf a]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tangentCoords_eq_inr_snd hz (genDualBase_eq K) hinf j,
      snd_tangentCoords_tangentOf hz (genDualBase_eq K) c j]
    change (TrivSqZeroExt.inl (m a i j) * TrivSqZeroExt.inr (c j)).snd = m a i j * c j
    simp [TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm]
  funext j
  change (tangentCoords w (tangentOf hz (genDualBase_eq K) ((m a).mulVec c)) j).snd = _
  rw [h_act_eq, hw.tangentCoords_smul (genDualBase_eq K) hinf a]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangentCoords_eq_inr_snd hw (genDualBase_eq K) hinf k]
  change (TrivSqZeroExt.inl (m' a j k) *
    TrivSqZeroExt.inr (chartChange w hz (genDualBase_eq K) c k)).snd = _
  simp [TrivSqZeroExt.snd_mul, smul_eq_mul, mul_comm]

/-- The `O`-action on `lieLattice A z` given by `(m a).mulVec`, descended to
`lieLattice A z ⧸ (Q • ⊤)`. -/
def lieLatticeQuotAction {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m) (Q : Ideal (𝓞 K)) (a : O) :
    (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))) →ₗ[𝓞 K]
      (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))) :=
  let f : lieLattice A z →ₗ[𝓞 K] lieLattice A z :=
    { toFun := fun x ↦ ⟨(m a).mulVec x.1, lieLattice_mulVec_mem hz a x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add (m a) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (by
        funext i
        change ∑ j, m a i j * (algebraMap (𝓞 K) K r * x.1 j) =
          algebraMap (𝓞 K) K r * ∑ j, m a i j * x.1 j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring) }
  Submodule.mapQ (Q • ⊤) (Q • ⊤) f (by
    rw [Submodule.smul_le]
    intro q hq x _
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul hq Submodule.mem_top)

@[simp]
lemma lieLatticeQuotAction_mk {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m) (Q : Ideal (𝓞 K)) (a : O) (x : lieLattice A z) :
    lieLatticeQuotAction hz Q a (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(m a).mulVec x.1, lieLattice_mulVec_mem hz a x.2⟩ := rfl

/-- **Exact local-basis reduction isomorphism of the Lie lattice modulo a maximal ideal `Q`:**
from `erh-14`'s `exists_local_basis_lieLattice` and `lieLattice_mulVec_mem`, constructs at every
maximal ideal `Q` of `𝓞 K`:
* a smooth chart `w : Fin n → Γ(A.left, W)` at the zero section over `S = Localization.Away g`
  (`g ∉ Q`), with residue map `πQ : S →+* 𝓞 K ⧸ Q`,
* an explicit `(𝓞 K ⧸ Q)`-linear equivalence
  `eQ : (lieLattice A z ⧸ (Q • ⊤)) ≃ₗ[𝓞 K ⧸ Q] (Fin n → 𝓞 K ⧸ Q)`,
* the canonical reduced action matrices `M_Q : O → Matrix (Fin n) (Fin n) (𝓞 K ⧸ Q)`,
intertwining `lieLatticeQuotAction hz Q a` with `M_Q a *ᵥ ·` and characterized directly by `m'`. -/
theorem exists_lieLatticeQuot_equiv_of_smooth {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι (of K)} (hz : IsLieChart A (genericBase K) V z m)
    (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal] :
    letI : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
    ∃ (g : 𝓞 K) (hg : g ∉ Q) (ρ : Localization.Away g →+* K)
      (W : A.left.Opens) (w : Fin n → Γ(A.left, W))
      (m' : O → Matrix (Fin n) (Fin n) (of K)) (_ : IsLieChart A (genericBase K) W w m')
      (eQ : (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))) ≃ₗ[𝓞 K ⧸ Q]
        (Fin n → 𝓞 K ⧸ Q))
      (M_Q : O → Matrix (Fin n) (Fin n) (𝓞 K ⧸ Q)),
      ρ.comp (algebraMap (𝓞 K) (Localization.Away g)) = algebraMap (𝓞 K) K ∧
      LandsIn (0 : Over.mk (algDualBase K (Localization.Away g)) ⟶ A).left W ∧
      (∀ (a : O) (v : lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))),
        eQ (lieLatticeQuotAction hz Q a v) = M_Q a *ᵥ eQ v) ∧
      (∀ (k : Fin n), ∃ d : 𝓞 K, d ∉ Q ∧ ∀ (a : O) (j : Fin n),
        ∃ s : Localization.Away g,
          ρ s = algebraMap (𝓞 K) K d * m' a j k ∧
          Ideal.Quotient.mk Q d * M_Q a j k =
            IsLocalization.Away.lift g
              (IsUnit.mk0 (Ideal.Quotient.mk Q g) (mt Ideal.Quotient.eq_zero_iff_mem.1 hg)) s) := by
  classical
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  obtain ⟨g, ρ, W, w, m', hw, hg, hρ, h0, h_into, h_from⟩ :=
    exists_local_basis_lieLattice hsm hz Q
  have hρ_apply (r : 𝓞 K) : ρ (algebraMap (𝓞 K) (Localization.Away g) r) = algebraMap (𝓞 K) K r :=
    RingHom.congr_fun hρ r
  have hρ_inj : Function.Injective ρ := by
    intro s₁ s₂ hs
    obtain ⟨⟨a₁, ⟨_, m₁, rfl⟩⟩, hs₁⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) s₁
    obtain ⟨⟨a₂, ⟨_, m₂, rfl⟩⟩, hs₂⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) s₂
    rw [← hs₁, ← hs₂] at hs ⊢
    have h1 (a : 𝓞 K) (m : ℕ) :
        algebraMap (𝓞 K) K (g ^ m) *
          ρ (IsLocalization.mk' (Localization.Away g) a (⟨g ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers g)) =
          algebraMap (𝓞 K) K a := by
      rw [← hρ_apply, ← map_mul]
      exact (congrArg ρ (IsLocalization.mk'_spec' (Localization.Away g) a
        (⟨g ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers g))).trans (hρ_apply a)
    have hmul : algebraMap (𝓞 K) K (g ^ m₂ * a₁) = algebraMap (𝓞 K) K (g ^ m₁ * a₂) := by
      rw [map_mul, map_mul, ← h1 a₁ m₁, ← h1 a₂ m₂, hs]
      ring
    have ha : g ^ m₂ * a₁ = g ^ m₁ * a₂ := FaithfulSMul.algebraMap_injective (𝓞 K) K hmul
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (𝓞 K) (Localization.Away g)) ha
  have hg_unit : IsUnit (Ideal.Quotient.mk Q g) :=
    IsUnit.mk0 _ (mt Ideal.Quotient.eq_zero_iff_mem.1 hg)
  let πQ : Localization.Away g →+* (𝓞 K ⧸ Q) := IsLocalization.Away.lift g hg_unit
  have hπQ_apply (r : 𝓞 K) : πQ (algebraMap (𝓞 K) (Localization.Away g) r) = Ideal.Quotient.mk Q r :=
    RingHom.congr_fun (IsLocalization.Away.lift_comp g hg_unit) r
  let C : (ι → K) ≃ₗ[K] (Fin n → K) := chartChangeEquiv w hz hw (genDualBase_eq K)
  have hC_apply (c : ι → K) : C c = chartChange w hz (genDualBase_eq K) c := rfl
  let liftS (x : lieLattice A z) (k : Fin n) : Localization.Away g :=
    (h_into x.1 x.2 k).choose
  have hliftS (x : lieLattice A z) (k : Fin n) : ρ (liftS x k) = C x.1 k :=
    (h_into x.1 x.2 k).choose_spec
  let red : lieLattice A z →ₗ[𝓞 K] (Fin n → 𝓞 K ⧸ Q) :=
    { toFun := fun x k ↦ πQ (liftS x k)
      map_add' := fun x y ↦ funext fun k ↦ by
        rw [Pi.add_apply, ← map_add]
        congr 1
        apply hρ_inj
        rw [hliftS, map_add, hliftS, hliftS, Submodule.coe_add, map_add, Pi.add_apply]
      map_smul' := fun r x ↦ funext fun k ↦ by
        change πQ (liftS (r • x) k) = Ideal.Quotient.mk Q r * πQ (liftS x k)
        rw [← hπQ_apply r, ← map_mul]
        congr 1
        apply hρ_inj
        rw [hliftS, map_mul, hρ_apply, hliftS]
        have hx : (r • x).1 = algebraMap (𝓞 K) K r • x.1 := by
          funext i
          change r • x.1 i = algebraMap (𝓞 K) K r * x.1 i
          rw [Algebra.smul_def]
        rw [hx, map_smul, Pi.smul_apply, smul_eq_mul] }
  have hc_from (k : Fin n) :
      ∃ d : 𝓞 K, d ∉ Q ∧ d • C.symm (Pi.single k (1 : K)) ∈ lieLattice A z := by
    refine h_from (C.symm (Pi.single k 1)) fun j ↦ ?_
    rw [← hC_apply, C.apply_symm_apply]
    by_cases hjk : j = k
    · subst hjk; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne hjk]⟩
  choose d hdQ hd_mem using hc_from
  have hker : LinearMap.ker red = (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z)) := by
    apply le_antisymm
    · intro x hx
      have ha_ex (k : Fin n) : ∃ (a : 𝓞 K) (mk : ℕ), a ∈ Q ∧
          liftS x k =
            IsLocalization.mk' (Localization.Away g) a (⟨g ^ mk, ⟨mk, rfl⟩⟩ : Submonoid.powers g) := by
        obtain ⟨⟨a, ⟨_, mk, rfl⟩⟩, hs⟩ :=
          IsLocalization.mk'_surjective (Submonoid.powers g) (liftS x k)
        refine ⟨a, mk, ?_, hs.symm⟩
        have hzero : πQ (liftS x k) = 0 := congrFun hx k
        rw [← hs] at hzero
        have hspec := congrArg πQ
          (IsLocalization.mk'_spec' (Localization.Away g) a (⟨g ^ mk, ⟨mk, rfl⟩⟩ : Submonoid.powers g))
        rw [map_mul, hzero, mul_zero, hπQ_apply] at hspec
        exact Ideal.Quotient.eq_zero_iff_mem.1 hspec.symm
      choose a mk haQ hmk using ha_ex
      let D : 𝓞 K := (∏ k : Fin n, d k) * (∏ k : Fin n, g ^ mk k)
      have hDQ : D ∉ Q := by
        intro hmem
        rcases hQ.isPrime.mem_or_mem hmem with h1 | h2
        · obtain ⟨k, -, hk⟩ := hQ.isPrime.prod_mem_iff.1 h1
          exact hdQ k hk
        · obtain ⟨k, -, hk⟩ := hQ.isPrime.prod_mem_iff.1 h2
          exact hg (hQ.isPrime.mem_of_pow_mem (mk k) hk)
      let yk (k : Fin n) : lieLattice A z :=
        ((∏ j ∈ Finset.univ.erase k, d j) * (∏ j ∈ Finset.univ.erase k, g ^ mk j)) •
          ⟨d k • C.symm (Pi.single k 1), hd_mem k⟩
      have hDx : D • x = ∑ k : Fin n, a k • yk k := by
        apply Subtype.ext
        apply C.injective
        have h_lhs : C (D • x).1 = algebraMap (𝓞 K) K D • C x.1 := by
          have : (D • x).1 = algebraMap (𝓞 K) K D • x.1 := by
            funext i
            change D • x.1 i = algebraMap (𝓞 K) K D * x.1 i
            rw [Algebra.smul_def]
          rw [this, map_smul]
        rw [h_lhs, Submodule.coe_sum, map_sum]
        funext j
        rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have h_term (k : Fin n) : C (a k • yk k).1 j =
            if j = k then algebraMap (𝓞 K) K (a k) * algebraMap (𝓞 K) K (∏ i : Fin n, d i) *
              algebraMap (𝓞 K) K (∏ i ∈ Finset.univ.erase k, g ^ mk i) else 0 := by
          have hcoef : (a k • yk k).1 =
              algebraMap (𝓞 K) K (a k * (∏ i : Fin n, d i) *
                (∏ i ∈ Finset.univ.erase k, g ^ mk i)) • C.symm (Pi.single k (1 : K)) := by
            funext i
            have hdprod : d k * ∏ j ∈ Finset.univ.erase k, d j = ∏ j : Fin n, d j :=
              Finset.mul_prod_erase Finset.univ d (Finset.mem_univ k)
            change algebraMap (𝓞 K) K (a k) *
                (algebraMap (𝓞 K) K ((∏ j ∈ Finset.univ.erase k, d j) *
                  (∏ j ∈ Finset.univ.erase k, g ^ mk j)) *
                  (algebraMap (𝓞 K) K (d k) * C.symm (Pi.single k (1 : K)) i)) =
              algebraMap (𝓞 K) K (a k * (∏ j : Fin n, d j) *
                (∏ j ∈ Finset.univ.erase k, g ^ mk j)) * C.symm (Pi.single k (1 : K)) i
            rw [← hdprod]
            simp only [map_mul]
            ring
          rw [hcoef, map_smul, C.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            map_mul, map_mul]
          split_ifs <;> ring
        simp only [h_term, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hspec := congrArg ρ
          (IsLocalization.mk'_spec' (Localization.Away g) (a j)
            (⟨g ^ mk j, ⟨mk j, rfl⟩⟩ : Submonoid.powers g))
        rw [map_mul, ← hmk j, hliftS, hρ_apply, hρ_apply] at hspec
        dsimp only [D]
        rw [map_mul, ← Finset.mul_prod_erase Finset.univ (fun i ↦ g ^ mk i) (Finset.mem_univ j),
          map_mul]
        calc
          algebraMap (𝓞 K) K (∏ k : Fin n, d k) *
              (algebraMap (𝓞 K) K (g ^ mk j) *
                algebraMap (𝓞 K) K (∏ x ∈ Finset.univ.erase j, g ^ mk x)) * C x.1 j
              = algebraMap (𝓞 K) K (∏ k : Fin n, d k) *
                  algebraMap (𝓞 K) K (∏ x ∈ Finset.univ.erase j, g ^ mk x) *
                  (algebraMap (𝓞 K) K (g ^ mk j) * C x.1 j) := by ring
          _ = algebraMap (𝓞 K) K (∏ k : Fin n, d k) *
                algebraMap (𝓞 K) K (∏ x ∈ Finset.univ.erase j, g ^ mk x) *
                algebraMap (𝓞 K) K (a j) := by rw [hspec]
          _ = algebraMap (𝓞 K) K (a j) * algebraMap (𝓞 K) K (∏ k : Fin n, d k) *
                algebraMap (𝓞 K) K (∏ x ∈ Finset.univ.erase j, g ^ mk x) := by ring
      have hDmem : D • x ∈ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z)) := by
        rw [hDx]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem_smul (haQ k) Submodule.mem_top
      have htop : Ideal.span {D} ⊔ Q = ⊤ := by
        by_contra hne
        have hEq : Q = Ideal.span {D} ⊔ Q := hQ.eq_of_le hne le_sup_right
        have hle : Ideal.span {D} ≤ Q := hEq ▸ le_sup_left
        exact hDQ (hle (Ideal.subset_span rfl))
      obtain ⟨u, hu, q, hq, huq⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hu
      have hx_eq : x = r • (D • x) + q • x := by
        rw [smul_smul, ← add_smul, huq, one_smul]
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ r hDmem)
        (Submodule.smul_mem_smul hq Submodule.mem_top)
    · rw [Submodule.smul_le]
      intro q hq x _
      rw [LinearMap.mem_ker, map_smul]
      funext k
      change Ideal.Quotient.mk Q q * πQ (liftS x k) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_mul]
  have hsurj : Function.Surjective red := by
    intro v
    have hdk_unit (k : Fin n) : Ideal.Quotient.mk Q (d k) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.1 (hdQ k)
    have hr_ex (k : Fin n) : ∃ r : 𝓞 K, Ideal.Quotient.mk Q r = v k * (Ideal.Quotient.mk Q (d k))⁻¹ :=
      Ideal.Quotient.mk_surjective _
    choose r hr using hr_ex
    refine ⟨∑ k : Fin n, r k • ⟨d k • C.symm (Pi.single k 1), hd_mem k⟩, funext fun j ↦ ?_⟩
    rw [map_sum, Finset.sum_apply]
    have hterm (k : Fin n) :
        red (r k • ⟨d k • C.symm (Pi.single k 1), hd_mem k⟩) j =
          if j = k then v k else 0 := by
      rw [map_smul]
      change Ideal.Quotient.mk Q (r k) * red ⟨d k • C.symm (Pi.single k 1), hd_mem k⟩ j = _
      rw [hr k]
      have hred_dk : red ⟨d k • C.symm (Pi.single k 1), hd_mem k⟩ j =
          if j = k then Ideal.Quotient.mk Q (d k) else 0 := by
        change πQ (liftS ⟨d k • C.symm (Pi.single k 1), hd_mem k⟩ j) = _
        have hval : C (d k • C.symm (Pi.single k (1 : K))) j =
            algebraMap (𝓞 K) K (if j = k then d k else 0) := by
          have hsm : (d k • C.symm (Pi.single k (1 : K))) =
              algebraMap (𝓞 K) K (d k) • C.symm (Pi.single k (1 : K)) := by
            funext i
            change d k • _ = algebraMap (𝓞 K) K (d k) * _
            rw [Algebra.smul_def]
          rw [hsm, map_smul, C.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> simp
        have hlift : liftS ⟨d k • C.symm (Pi.single k 1), hd_mem k⟩ j =
            algebraMap (𝓞 K) (Localization.Away g) (if j = k then d k else 0) := by
          apply hρ_inj
          rw [hliftS, hρ_apply]
          exact hval
        rw [hlift, hπQ_apply]
        split_ifs <;> simp
      rw [hred_dk]
      split_ifs with hjk
      · subst hjk
        rw [mul_assoc, inv_mul_cancel₀ (hdk_unit j), mul_one]
      · simp
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let redQ_O : (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))) ≃ₗ[𝓞 K]
      (Fin n → 𝓞 K ⧸ Q) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (red.quotKerEquivOfSurjective hsurj)
  let eQ : (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))) ≃ₗ[𝓞 K ⧸ Q]
      (Fin n → 𝓞 K ⧸ Q) :=
    { toEquiv := redQ_O.toEquiv
      map_add' := redQ_O.map_add'
      map_smul' := fun c v ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change redQ_O (r • Submodule.Quotient.mk x) = Ideal.Quotient.mk Q r • redQ_O (Submodule.Quotient.mk x)
        rw [map_smul]
        rfl }
  have heQ_mk (x : lieLattice A z) : eQ (Submodule.Quotient.mk x) = red x := rfl
  have hm'_mem (a : O) (j k : Fin n) :
      ∃ s : Localization.Away g, ρ s = algebraMap (𝓞 K) K (d k) * m' a j k := by
    have hmem : (m a).mulVec (d k • C.symm (Pi.single k 1)) ∈ lieLattice A z :=
      lieLattice_mulVec_mem hz a (hd_mem k)
    obtain ⟨s, hs⟩ := h_into _ hmem j
    refine ⟨s, hs.trans ?_⟩
    rw [chartChange_mulVec hz hw a]
    have hsm : (d k • C.symm (Pi.single k (1 : K))) =
        algebraMap (𝓞 K) K (d k) • C.symm (Pi.single k (1 : K)) := by
      funext i
      change d k • _ = algebraMap (𝓞 K) K (d k) * _
      rw [Algebra.smul_def]
    rw [← hC_apply, hsm, map_smul, C.apply_symm_apply, Matrix.mulVec_smul, Pi.smul_apply,
      Matrix.mulVec_single_one, smul_eq_mul]
    rfl
  let M_Q (a : O) : Matrix (Fin n) (Fin n) (𝓞 K ⧸ Q) :=
    Matrix.of fun j k ↦ (Ideal.Quotient.mk Q (d k))⁻¹ * πQ (hm'_mem a j k).choose
  refine ⟨g, hg, ρ, W, w, m', hw, eQ, M_Q, hρ, h0, ?_, ?_⟩
  · intro a v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [lieLatticeQuotAction_mk, heQ_mk, heQ_mk]
    funext j
    have hdk_ne (k : Fin n) : Ideal.Quotient.mk Q (d k) ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.1 (hdQ k)
    let D : 𝓞 K := ∏ k : Fin n, d k
    have hD_ne : Ideal.Quotient.mk Q D ≠ 0 := by
      intro h0
      obtain ⟨k, -, hk⟩ := hQ.isPrime.prod_mem_iff.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
      exact hdQ k hk
    apply mul_left_cancel₀ hD_ne
    have h_eq_K : ρ (algebraMap (𝓞 K) (Localization.Away g) D *
        liftS ⟨(m a).mulVec x.1, lieLattice_mulVec_mem hz a x.2⟩ j) =
        ρ (∑ k : Fin n,
          algebraMap (𝓞 K) (Localization.Away g) (∏ i ∈ Finset.univ.erase k, d i) *
            (hm'_mem a j k).choose * liftS x k) := by
      rw [map_mul, hρ_apply, hliftS, hC_apply, chartChange_mulVec hz hw a x.1, map_sum,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, hρ_apply, (hm'_mem a j k).choose_spec, hliftS, ← hC_apply]
      dsimp only [D]
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ k), map_mul]
      ring
    have h_eq_Q := congrArg πQ (hρ_inj h_eq_K)
    rw [map_mul, hπQ_apply, map_sum] at h_eq_Q
    change Ideal.Quotient.mk Q D * πQ (liftS ⟨(m a).mulVec x.1, lieLattice_mulVec_mem hz a x.2⟩ j) = _
    rw [h_eq_Q]
    change ∑ k : Fin n, πQ (algebraMap (𝓞 K) (Localization.Away g) (∏ i ∈ Finset.univ.erase k, d i) *
        (hm'_mem a j k).choose * liftS x k) =
      Ideal.Quotient.mk Q D * ∑ k : Fin n, M_Q a j k * πQ (liftS x k)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, hπQ_apply]
    dsimp only [D, M_Q, Matrix.of_apply]
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ k), map_mul]
    calc
      Ideal.Quotient.mk Q (∏ x ∈ Finset.univ.erase k, d x) *
          πQ (hm'_mem a j k).choose * πQ (liftS x k)
          = Ideal.Quotient.mk Q (∏ x ∈ Finset.univ.erase k, d x) *
              (Ideal.Quotient.mk Q (d k) * (Ideal.Quotient.mk Q (d k))⁻¹) *
              πQ (hm'_mem a j k).choose * πQ (liftS x k) := by
              rw [mul_inv_cancel₀ (hdk_ne k), mul_one]
      _ = Ideal.Quotient.mk Q (d k) * Ideal.Quotient.mk Q (∏ x ∈ Finset.univ.erase k, d x) *
            ((Ideal.Quotient.mk Q (d k))⁻¹ * πQ (hm'_mem a j k).choose * πQ (liftS x k)) := by
            ring
  · intro k
    refine ⟨d k, hdQ k, fun a j ↦ ⟨(hm'_mem a j k).choose, (hm'_mem a j k).choose_spec, ?_⟩⟩
    dsimp only [M_Q, Matrix.of_apply]
    rw [← mul_assoc, mul_inv_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.1 (hdQ k)), one_mul]

end New.Arakelov

namespace ERH.MarkedCotangent

open New New.Colmez New.Arakelov

/-- A field homomorphism `φ : kQ →+* Ω` applied coordinatewise preserves `LinearIndependent` of
pairs in `Fin n → kQ`. -/
lemma linearIndependent_finTwo_map {kQ Ω : Type*} [Field kQ] [Field Ω] {n : ℕ}
    (φ : kQ →+* Ω) (v : Fin 2 → Fin n → kQ) (hv : LinearIndependent kQ v) :
    LinearIndependent Ω (fun i : Fin 2 ↦ fun j : Fin n ↦ φ (v i j)) := by
  have hv0 : v 0 ≠ 0 := hv.ne_zero 0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v 0 i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  let c : kQ := v 1 i₀ / v 0 i₀
  have hv1_ne : v 1 ≠ c • v 0 := by
    intro h
    have h0 := (Fintype.linearIndependent_iff.1 hv) ![(-c), 1] (by
      rw [Fin.sum_univ_two]
      simp [h]) 1
    exact one_ne_zero h0
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, v 1 j₀ ≠ c * v 0 j₀ := by
    by_contra h
    push Not at h
    exact hv1_ne (funext fun j ↦ h j)
  have hdet : v 0 i₀ * v 1 j₀ - v 0 j₀ * v 1 i₀ ≠ 0 := by
    intro h0
    apply hj₀
    dsimp only [c]
    field_simp [hi₀]
    linear_combination h0
  have hdetΩ : φ (v 0 i₀) * φ (v 1 j₀) - φ (v 0 j₀) * φ (v 1 i₀) ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero φ).2 hdet
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hi := congrFun hg i₀
  have hj := congrFun hg j₀
  rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Pi.zero_apply] at hi hj
  have hg0 : g 0 = 0 := by
    apply (mul_eq_zero.1 (show g 0 * (φ (v 0 i₀) * φ (v 1 j₀) - φ (v 0 j₀) * φ (v 1 i₀)) = 0 by
      linear_combination φ (v 1 j₀) * hi - φ (v 1 i₀) * hj)).resolve_right hdetΩ
  have hg1 : g 1 = 0 := by
    apply (mul_eq_zero.1 (show g 1 * (φ (v 0 i₀) * φ (v 1 j₀) - φ (v 0 j₀) * φ (v 1 i₀)) = 0 by
      linear_combination φ (v 0 i₀) * hj - φ (v 0 j₀) * hi)).resolve_right hdetΩ
  intro idx
  fin_cases idx
  · exact hg0
  · exact hg1

/-- **Automatic `HasSeparatingRowsAt` from `exists_lieLatticeQuot_equiv_of_smooth`:**
for any smooth `A / Spec (𝓞 K)` with an `𝓞 E`-eigen-chart `z` (`m a = diag (emb · a)`), if the
reduced chart action matrices `M_Q` (from `exists_lieLatticeQuot_equiv_of_smooth`) over some
extension field `φ : 𝓞 K ⧸ Q →+* Ω` admit Raynaud's separating eigen-rows `(G, μ, a₀)` for every
prime `w ∈ finPlacesAbove E p`, then `HasSeparatingRowsAt emb (lieLattice A z) h_stable Q` holds
with `θ`, `h_equiv`, and `h_li` all discharged automatically. -/
theorem hasSeparatingRowsAt_of_localBasis_rows
    {E K ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι]
    {A : Over (Spec (of (𝓞 K)))} [New.AddObj A] [New.ModuleObj (𝓞 E) A]
    {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : 𝓞 E → Matrix ι ι (of K)}
    (hz : New.IsLieChart A (genericBase K) V z m)
    (emb : ι → E →+* K) (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun i ↦ emb i (a : E)))
    (h_stable : ∀ (a : 𝓞 E) (x : ι → K), x ∈ lieLattice A z → (fun i ↦ emb i a * x i) ∈ lieLattice A z)
    (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal] (p : ℕ) [hp : Fact p.Prime] (hpQ : (p : 𝓞 K) ∈ Q)
    (h_rows :
      letI : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
      ∀ (g : 𝓞 K) (_ : g ∉ Q) (ρ : Localization.Away g →+* K)
        (W : A.left.Opens) (w : Fin n → Γ(A.left, W))
        (m' : 𝓞 E → Matrix (Fin n) (Fin n) (of K)) (_ : New.IsLieChart A (genericBase K) W w m')
        (eQ : (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))) ≃ₗ[𝓞 K ⧸ Q]
          (Fin n → 𝓞 K ⧸ Q))
        (M_Q : 𝓞 E → Matrix (Fin n) (Fin n) (𝓞 K ⧸ Q)),
        ρ.comp (algebraMap (𝓞 K) (Localization.Away g)) = algebraMap (𝓞 K) K →
        LandsIn (0 : Over.mk (algDualBase K (Localization.Away g)) ⟶ A).left W →
        (∀ (a : 𝓞 E) (v : lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))),
          eQ (lieLatticeQuotAction hz Q a v) = M_Q a *ᵥ eQ v) →
        ∃ (Ω : Type) (_ : Field Ω) (φ : 𝓞 K ⧸ Q →+* Ω),
          ∀ wE ∈ finPlacesAbove E p, ∃ (J : Type) (G : J → Fin n → Ω) (μ : J → Ω) (a₀ : 𝓞 E),
            Function.Injective μ ∧
            (∀ (j : J) (v : Fin n → Ω), (∀ b ∈ wE.asIdeal, (M_Q b).map φ *ᵥ v = 0) →
              G j ⬝ᵥ ((M_Q a₀).map φ *ᵥ v) = μ j * (G j ⬝ᵥ v)) ∧
            ∀ v : Fin n → Ω, (∀ b ∈ wE.asIdeal, (M_Q b).map φ *ᵥ v = 0) →
              (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    HasSeparatingRowsAt emb (lieLattice A z) h_stable Q := by
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  obtain ⟨g, hg, ρ, W, w, m', hw, eQ, M_Q, hρ, h0, h_eq, -⟩ :=
    exists_lieLatticeQuot_equiv_of_smooth hsm hz Q
  obtain ⟨Ω, hFieldΩ, φ, h_ray⟩ := h_rows g hg ρ W w m' hw eQ M_Q hρ h0 h_eq
  let θ : (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))) →ₛₗ[φ] (Fin n → Ω) :=
    { toFun := fun v j ↦ φ (eQ v j)
      map_add' := fun u v ↦ funext fun j ↦ by simp [map_add]
      map_smul' := fun c v ↦ funext fun j ↦ by simp [map_mul] }
  refine ⟨p, hp, Ω, Fin n, hFieldΩ, inferInstance, φ, θ, fun a ↦ (M_Q a).map φ, hpQ, ?_, ?_, h_ray⟩
  · intro a v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hact : quotAction (fun i ↦ ringOfIntegersMap (emb i)) (lieLattice A z) h_stable Q a
        (Submodule.Quotient.mk x) = lieLatticeQuotAction hz Q a (Submodule.Quotient.mk x) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      apply Subtype.ext
      funext i
      change emb i (a : E) * x.1 i = (m a *ᵥ x.1) i
      rw [hm a, Matrix.mulVec_diagonal]
    rw [hact]
    funext j
    change φ (eQ (lieLatticeQuotAction hz Q a (Submodule.Quotient.mk x)) j) = _
    rw [h_eq a (Submodule.Quotient.mk x)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    rfl
  · intro b hb
    have hb' : LinearIndependent (𝓞 K ⧸ Q) (fun i : Fin 2 ↦ eQ (b i)) :=
      (eQ.toLinearMap.linearIndependent_iff eQ.ker).2 hb
    exact linearIndependent_finTwo_map φ (fun i ↦ eQ (b i)) hb'

/-- **Chart-free `HasSeparatingRowsAt` from intrinsic reduced Lie-action matrices at `Q`:**
requires NO mention of `z`, `lieLattice`, `eQ`, `θ`, `h_li`, or `h_equiv` — only that for any
smooth chart `w` at the zero section over `Localization.Away g` (`g ∉ Q`) and its canonically
reduced action matrices `M_Q` (characterized by `d_k * m' a j k = ρ s` and `d_k * M_Q a j k = πQ s`),
Raynaud's separating eigen-rows `(G, μ, a₀)` exist over some extension field `φ : 𝓞 K ⧸ Q →+* Ω`. -/
theorem hasSeparatingRowsAt_of_intrinsic_localBasis_rows
    {E K ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι]
    {A : Over (Spec (of (𝓞 K)))} [New.AddObj A] [New.ModuleObj (𝓞 E) A]
    {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : 𝓞 E → Matrix ι ι (of K)}
    (hz : New.IsLieChart A (genericBase K) V z m)
    (emb : ι → E →+* K) (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun i ↦ emb i (a : E)))
    (h_stable : ∀ (a : 𝓞 E) (x : ι → K), x ∈ lieLattice A z → (fun i ↦ emb i a * x i) ∈ lieLattice A z)
    (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal] (p : ℕ) [hp : Fact p.Prime] (hpQ : (p : 𝓞 K) ∈ Q)
    (h_rows :
      letI : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
      ∀ (g : 𝓞 K) (hg : g ∉ Q) (ρ : Localization.Away g →+* K)
        (W : A.left.Opens) (w : Fin n → Γ(A.left, W))
        (m' : 𝓞 E → Matrix (Fin n) (Fin n) (of K)) (_ : New.IsLieChart A (genericBase K) W w m')
        (M_Q : 𝓞 E → Matrix (Fin n) (Fin n) (𝓞 K ⧸ Q)),
        ρ.comp (algebraMap (𝓞 K) (Localization.Away g)) = algebraMap (𝓞 K) K →
        LandsIn (0 : Over.mk (algDualBase K (Localization.Away g)) ⟶ A).left W →
        (∀ (k : Fin n), ∃ d : 𝓞 K, d ∉ Q ∧ ∀ (a : 𝓞 E) (j : Fin n),
          ∃ s : Localization.Away g,
            ρ s = algebraMap (𝓞 K) K d * m' a j k ∧
            Ideal.Quotient.mk Q d * M_Q a j k =
              IsLocalization.Away.lift g
                (IsUnit.mk0 (Ideal.Quotient.mk Q g) (mt Ideal.Quotient.eq_zero_iff_mem.1 hg)) s) →
        ∃ (Ω : Type) (_ : Field Ω) (φ : 𝓞 K ⧸ Q →+* Ω),
          ∀ wE ∈ finPlacesAbove E p, ∃ (J : Type) (G : J → Fin n → Ω) (μ : J → Ω) (a₀ : 𝓞 E),
            Function.Injective μ ∧
            (∀ (j : J) (v : Fin n → Ω), (∀ b ∈ wE.asIdeal, (M_Q b).map φ *ᵥ v = 0) →
              G j ⬝ᵥ ((M_Q a₀).map φ *ᵥ v) = μ j * (G j ⬝ᵥ v)) ∧
            ∀ v : Fin n → Ω, (∀ b ∈ wE.asIdeal, (M_Q b).map φ *ᵥ v = 0) →
              (∀ j, G j ⬝ᵥ v = 0) → v = 0) :
    HasSeparatingRowsAt emb (lieLattice A z) h_stable Q := by
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  obtain ⟨g, hg, ρ, W, w, m', hw, eQ, M_Q, hρ, h0, h_eq, h_mat⟩ :=
    exists_lieLatticeQuot_equiv_of_smooth hsm hz Q
  obtain ⟨Ω, hFieldΩ, φ, h_ray⟩ := h_rows g hg ρ W w m' hw M_Q hρ h0 h_mat
  let θ : (lieLattice A z ⧸ (Q • ⊤ : Submodule (𝓞 K) (lieLattice A z))) →ₛₗ[φ] (Fin n → Ω) :=
    { toFun := fun v j ↦ φ (eQ v j)
      map_add' := fun u v ↦ funext fun j ↦ by simp [map_add]
      map_smul' := fun c v ↦ funext fun j ↦ by simp [map_mul] }
  refine ⟨p, hp, Ω, Fin n, hFieldΩ, inferInstance, φ, θ, fun a ↦ (M_Q a).map φ, hpQ, ?_, ?_, h_ray⟩
  · intro a v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hact : quotAction (fun i ↦ ringOfIntegersMap (emb i)) (lieLattice A z) h_stable Q a
        (Submodule.Quotient.mk x) = lieLatticeQuotAction hz Q a (Submodule.Quotient.mk x) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      apply Subtype.ext
      funext i
      change emb i (a : E) * x.1 i = (m a *ᵥ x.1) i
      rw [hm a, Matrix.mulVec_diagonal]
    rw [hact]
    funext j
    change φ (eQ (lieLatticeQuotAction hz Q a (Submodule.Quotient.mk x)) j) = _
    rw [h_eq a (Submodule.Quotient.mk x)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    rfl
  · intro b hb
    have hb' : LinearIndependent (𝓞 K ⧸ Q) (fun i : Fin 2 ↦ eQ (b i)) :=
      (eQ.toLinearMap.linearIndependent_iff eQ.ker).2 hb
    exact linearIndependent_finTwo_map φ (fun i ↦ eQ (b i)) hb'

/-- **`h_cyc` transfers unconditionally along any number-field base change `K ≤ T`:**
from `lieLattice_baseChange`, if `lieLattice A z` is cyclic modulo every maximal ideal of `𝓞 K`,
then `lieLattice A' (pullChart p z)` is cyclic modulo every maximal ideal of `𝓞 T`. -/
theorem h_cyc_baseChange
    {E : Type} [Field E] [NumberField E]
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T] (hKT : K ≤ T)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (emb : ι → E →+* K)
    {A : Over (Spec (of (𝓞 K)))} [New.AddObj A] [New.ModuleObj (𝓞 E) A]
    {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : 𝓞 E → Matrix ι ι (of K)}
    (hz : New.IsLieChart A (genericBase K) V z m)
    (h_cyc : ∀ Q_K : Ideal (𝓞 K), Q_K.IsMaximal →
      ∃ v ∈ lieLattice A z,
        lieLattice A z ≤
          Submodule.span (𝓞 K) (Set.range fun a : 𝓞 E ↦ fun i ↦ emb i a * v i) ⊔
            Q_K • lieLattice A z) :
    letI := (IntermediateField.inclusion hKT).toAlgebra
    ∀ {A' : Over (Spec (of (𝓞 T)))} [New.AddObj A'] [New.ModuleObj (𝓞 E) A']
      {p : (Over.map (intBase K T)).obj A' ⟶ A}
      (_ : IsGroupBaseChange (intBase K T) p)
      (Q_T : Ideal (𝓞 T)), Q_T.IsMaximal →
      ∃ v' ∈ lieLattice A' (pullChart p z),
        lieLattice A' (pullChart p z) ≤
          Submodule.span (𝓞 T)
            (Set.range fun a : 𝓞 E ↦ fun i ↦ (IntermediateField.inclusion hKT).toRingHom.comp (emb i) a * v' i) ⊔
            Q_T • lieLattice A' (pullChart p z) := by
  let : Algebra K T := (IntermediateField.inclusion hKT).toAlgebra
  intro A' _ _ p h_bc Q_T hQT
  let inclO : 𝓞 K →+* 𝓞 T := algebraMap (𝓞 K) (𝓞 T)
  let Q_K : Ideal (𝓞 K) := Q_T.comap inclO
  have hQK : Q_K.IsMaximal := by
    have : Module.Finite (𝓞 K) (𝓞 T) := Module.IsNoetherian.finite (𝓞 K) (𝓞 T)
    have hincl_int : inclO.IsIntegral := fun x ↦ IsIntegral.of_finite (R := 𝓞 K) x
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal inclO hincl_int Q_T
  obtain ⟨v, hv, hle⟩ := h_cyc Q_K hQK
  have hbc_lat := lieLattice_baseChange h_bc hsm hz
  let v' : ι → T := algebraMap K T ∘ v
  have hv' : v' ∈ lieLattice A' (pullChart p z) := by
    rw [hbc_lat]
    exact Submodule.subset_span ⟨v, hv, rfl⟩
  refine ⟨v', hv', ?_⟩
  rw [hbc_lat, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hle hx
  obtain ⟨y₁, hy₁, y₂, hy₂, hxy⟩ := Submodule.mem_sup.1 hx'
  have hcomp_add : (algebraMap K T ∘ x : ι → T) = (algebraMap K T ∘ y₁) + (algebraMap K T ∘ y₂) := by
    funext i
    simp only [Function.comp_apply, Pi.add_apply, ← map_add]
    exact congrArg (algebraMap K T) (congrFun hxy.symm i)
  change (algebraMap K T ∘ x : ι → T) ∈ _
  rw [hcomp_add]
  refine Submodule.add_mem_sup ?_ ?_
  · refine Submodule.span_induction (p := fun y _ ↦ (algebraMap K T ∘ y : ι → T) ∈
      Submodule.span (𝓞 T) (Set.range fun a : 𝓞 E ↦ fun i ↦
        (IntermediateField.inclusion hKT).toRingHom.comp (emb i) a * v' i)) ?_ ?_ ?_ ?_ hy₁
    · rintro _ ⟨a, rfl⟩
      refine Submodule.subset_span ⟨a, funext fun i ↦ ?_⟩
      simp only [Function.comp_apply, map_mul, RingHom.comp_apply, v']
      rfl
    · have : (algebraMap K T ∘ (0 : ι → K)) = 0 := funext fun _ ↦ map_zero _
      rw [this]
      exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ hu₁ hu₂
      have : (algebraMap K T ∘ (u₁ + u₂)) = (algebraMap K T ∘ u₁) + (algebraMap K T ∘ u₂) :=
        funext fun _ ↦ map_add _ _ _
      rw [this]
      exact Submodule.add_mem _ hu₁ hu₂
    · intro r u _ hu
      have : (algebraMap K T ∘ (r • u)) = (inclO r) • (algebraMap K T ∘ u) := by
        funext i
        simp only [Function.comp_apply, Pi.smul_apply, Algebra.smul_def, map_mul]
        congr 1
      rw [this]
      exact Submodule.smul_mem _ (inclO r) hu
  · rw [← hbc_lat]
    refine Submodule.smul_induction_on (p := fun y ↦ (algebraMap K T ∘ y : ι → T) ∈
      Q_T • lieLattice A' (pullChart p z)) hy₂ ?_ ?_
    · intro q hq u hu
      have hqT : inclO q ∈ Q_T := hq
      have huT : (algebraMap K T ∘ u : ι → T) ∈ lieLattice A' (pullChart p z) := by
        rw [hbc_lat]
        exact Submodule.subset_span ⟨u, hu, rfl⟩
      have hsm : (algebraMap K T ∘ (q • u)) = (inclO q) • (algebraMap K T ∘ u) := by
        funext i
        simp only [Function.comp_apply, Pi.smul_apply, Algebra.smul_def, map_mul]
        congr 1
      rw [hsm]
      exact Submodule.smul_mem_smul hqT huT
    · intro u₁ u₂ hu₁ hu₂
      have : (algebraMap K T ∘ (u₁ + u₂)) = (algebraMap K T ∘ u₁) + (algebraMap K T ∘ u₂) :=
        funext fun _ ↦ map_add _ _ _
      rw [this]
      exact Submodule.add_mem _ hu₁ hu₂

/-- **`h_cyc` transfers unconditionally along any nonzero diagonal coordinate rescaling
`c ↦ β * c`.** -/
theorem h_cyc_scale
    {E T ι : Type} [Field E] [Field T] [NumberField T]
    (emb : ι → E →+* T) (𝓛 𝓛' : Submodule (𝓞 T) (ι → T))
    (β : ι → T) (hβ : ∀ i, β i ≠ 0)
    (hlat : ∀ c : ι → T, c ∈ 𝓛 ↔ (fun i ↦ β i * c i) ∈ 𝓛')
    (Q : Ideal (𝓞 T))
    (h_cyc' : ∃ v' ∈ 𝓛',
      𝓛' ≤ Submodule.span (𝓞 T) (Set.range fun a : 𝓞 E ↦ fun i ↦ emb i a * v' i) ⊔ Q • 𝓛') :
    ∃ v ∈ 𝓛,
      𝓛 ≤ Submodule.span (𝓞 T) (Set.range fun a : 𝓞 E ↦ fun i ↦ emb i a * v i) ⊔ Q • 𝓛 := by
  obtain ⟨v', hv', hle'⟩ := h_cyc'
  let invScale (u : ι → T) : ι → T := fun i ↦ (β i)⁻¹ * u i
  have hinv_mem (u : ι → T) (hu : u ∈ 𝓛') : invScale u ∈ 𝓛 := by
    rw [hlat]
    convert hu using 1
    funext i
    simp [invScale, mul_inv_cancel_left₀ (hβ i)]
  refine ⟨invScale v', hinv_mem v' hv', fun c hc ↦ ?_⟩
  have hbc : (fun i ↦ β i * c i) ∈ 𝓛' := (hlat c).1 hc
  obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.1 (hle' hbc)
  have hc_eq : c = invScale y₁ + invScale y₂ := by
    funext i
    simp only [Pi.add_apply, invScale, ← mul_add]
    have hi := congrFun hsum i
    rw [Pi.add_apply] at hi
    rw [hi, inv_mul_cancel_left₀ (hβ i)]
  rw [hc_eq]
  refine Submodule.add_mem_sup ?_ ?_
  · refine Submodule.span_induction (p := fun y _ ↦ invScale y ∈
      Submodule.span (𝓞 T) (Set.range fun a : 𝓞 E ↦ fun i ↦ emb i a * invScale v' i))
      ?_ ?_ ?_ ?_ hy₁
    · rintro _ ⟨a, rfl⟩
      refine Submodule.subset_span ⟨a, funext fun i ↦ ?_⟩
      simp only [invScale]
      ring
    · have : invScale 0 = 0 := funext fun _ ↦ mul_zero _
      rw [this]
      exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ hu₁ hu₂
      have : invScale (u₁ + u₂) = invScale u₁ + invScale u₂ := funext fun _ ↦ mul_add _ _ _
      rw [this]
      exact Submodule.add_mem _ hu₁ hu₂
    · intro r u _ hu
      have : invScale (r • u) = r • invScale u := by
        funext i
        simp only [invScale, Pi.smul_apply, Algebra.smul_def]
        ring
      rw [this]
      exact Submodule.smul_mem _ r hu
  · refine Submodule.smul_induction_on (p := fun y ↦ invScale y ∈ Q • 𝓛) hy₂ ?_ ?_
    · intro q hq u hu
      have : invScale (q • u) = q • invScale u := by
        funext i
        simp only [invScale, Pi.smul_apply, Algebra.smul_def]
        ring
      rw [this]
      exact Submodule.smul_mem_smul hq (hinv_mem u hu)
    · intro u₁ u₂ hu₁ hu₂
      have : invScale (u₁ + u₂) = invScale u₁ + invScale u₂ := funext fun _ ↦ mul_add _ _ _
      rw [this]
      exact Submodule.add_mem _ hu₁ hu₂

end ERH.MarkedCotangent
