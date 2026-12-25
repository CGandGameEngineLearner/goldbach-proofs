import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ForAllDataMemFlatMap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.RuleUnfold
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DistConditionInr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SumMapMulLeftSum

noncomputable section

namespace ExplicitBounds.DepSmallCondition
open ArithmeticProofFramework Arithmetic
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

section CMFieldPropertiesImpl

variable {α β : Type}

private theorem arithmeticEq_9 (g : α → β) (x y : submoduleInProof_6 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem arithmeticEq_6 (g : α → β) (x y : submoduleInProof_6 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem submoduleIdentity_99 (g : α → β) (a : α) : (submoduleInProof_6.atom a).map g = submoduleInProof_6.atom (g a) := rfl

private theorem submoduleIdentity_71 (g : α → β) (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    (submoduleInProof_6.submoduleInProof_118 x₀ l).map g = submoduleInProof_6.submoduleInProof_118 (x₀.map g) (l.map (submoduleInProof_6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (submoduleInProof_6.inf (y.map g)) ih

private theorem submoduleIdentity_66 (g : α → β) (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    (submoduleInProof_6.submoduleInProof_45 x₀ l).map g = submoduleInProof_6.submoduleInProof_45 (x₀.map g) (l.map (submoduleInProof_6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (submoduleInProof_6.sup (y.map g)) ih

private theorem accCardIdentity_4 {γ : Type} (g : α → submoduleInProof_6 β) (h : β → γ) (x : submoduleInProof_6 α) :
    (x.accCard g).map h = x.accCard fun a => (g a).map h :=
  submoduleInProof_6.accCardIdentity _ _ _

end CMFieldPropertiesImpl

section UltrafilterTendstoAtTopRepData

variable {ι : Type} {dep : ι → ℕ} (s : UltrafilterTendstoAtTopRepData) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem depIdentity_52 (a : G.DepTightData dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.DepTightData dep V') := by
  unfold G.DepTightData.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem depInProof_65 :
    (G.UltrafilterTendstoAtTopRepData.M dep s (V := V)).map (G.DepTightData.map f) = G.UltrafilterTendstoAtTopRepData.M dep s (V := V') := by
  have hDepIdentity_5 : ∀ b, (G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s b : submoduleInProof_6 (G.DepTightData dep V)).map (G.DepTightData.map f) =
      G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s b := fun b =>
    congrArg₂ submoduleInProof_6.inf (congrArg submoduleInProof_6.atom (depIdentity_52 f hf _ rfl))
      (congrArg submoduleInProof_6.atom (depIdentity_52 f hf _ rfl))
  unfold G.UltrafilterTendstoAtTopRepData.M
  generalize (Finset.univ : Finset (G.FamElimInrDepNilData dep)).toList = L
  cases L with
  | nil => exact congrArg submoduleInProof_6.atom (depIdentity_52 f hf _ rfl)
  | cons b l =>
    rw [submoduleIdentity_71, hDepIdentity_5, List.map_map,
      show submoduleInProof_6.map (G.DepTightData.map f) ∘ G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s = G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s from funext hDepIdentity_5]

private theorem depInProof_73 :
    (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V)).map (G.DepTightData.map f) = G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V') := by
  unfold G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries
  rw [arithmeticEq_9, depInProof_65 s f hf, submoduleIdentity_66, List.map_map, submoduleIdentity_99,
    depIdentity_52 f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg submoduleInProof_6.atom (depIdentity_52 f hf _ rfl)

private theorem depIdentity_43 {W : Type} (g : W → V) (a : Arithmetic.IhCases ι W) :
    (G.UltrafilterTendstoAtTopRepData.S dep s (G.pointInProof g a)).map (G.DepTightData.map f) = G.UltrafilterTendstoAtTopRepData.S dep s (G.pointInProof (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.pointInProof, G.UltrafilterTendstoAtTopRepData.S]
    rw [arithmeticEq_6, arithmeticEq_9, depInProof_65 s f hf, depInProof_73 s f hf, submoduleIdentity_99]
    rfl
  | c ω γ =>
    simp only [G.pointInProof, G.UltrafilterTendstoAtTopRepData.S]
    rw [arithmeticEq_6, arithmeticEq_9, depInProof_65 s f hf, depInProof_73 s f hf, submoduleIdentity_99,
      depIdentity_52 f hf _ rfl]
    rfl

end UltrafilterTendstoAtTopRepData

theorem zModIdentity_158 (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ)
    (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool) (x : submoduleInProof_6 (Arithmetic.IhCases
        T.ι T.V)) :
    G.subInProof_4 s ζ E σ y' x =
      ((submoduleDepCarrier T s b x).map
        (G.DepTightData.map
            fun v : ExplicitBoundsCarrier_8 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval
        (G.prodGt_2 ζ E σ) := by
  unfold G.subInProof_4 submoduleDepCarrier
  rw [accCardIdentity_4]
  refine congrArg (submoduleInProof_6.eval _) (congrArg (fun F => submoduleInProof_6.accCard F x) (funext fun a => ?_))
  exact (depIdentity_43 s (fun v : ExplicitBoundsCarrier_8 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : ExplicitBoundsCarrier_8 T)) a).symm

theorem zModEqZero_2 (T : Arithmetic.FinDecDepRulesData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.ArithmeticBoundConditionCondition) (hV :
        Arithmetic.E.AdmLogSmallRulesData T Q J q y e)
    (hy' : ∀ v, Arithmetic.E.ZMODCondition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

private theorem ruleUnfold_3 : ArithmeticForAllDataCondition :=
  forAllDataMemFlatMap cardOneLePow distConditionMono distConditionInr ruleUnfold_2
    ruleHsize

private theorem NumberFieldOrderReductionCondition.relMulLeMulOfNonnegRight_2 {T : Arithmetic.FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : NumberFieldOrderReductionCondition T s m dp w ε) (h : ArithmeticPowBoundExpBoundValueData T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p}
    (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ) (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hred : L.ToLexCondition_3 T (submoduleDepCarrier_3 T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)) (h₁ : submoduleDepCarrier T s b u ∈ submoduleDepCarrier_3 T s)
    (h₂ : submoduleDepCarrier T s b u ⊓ submoduleDepCarrier T s b' u' ∈ submoduleDepCarrier_3 T s) :
    |RealValuedLattice.rel (L.subInProof_57 T b u) (L.subInProof_57 T b' u') -
        RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' u) (G.subInProof_4 s ζ E σ y' u')| ≤ 2 * (w * ε) := by
  have heightLeFinrank : ∀ x ∈ submoduleDepCarrier_3 T s, (subalgebraMvPolynomial_2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ((ruleUnfold_3 T s m h).1 x hx).2.trans hw)
      hε
  rw [zModIdentity_158 T s p W ζ σ E y' hy' b u,
    zModIdentity_158 T s p W ζ σ E y' hy' b' u', two_mul]
  exact relAbsLe _ _ _ _ _ _ ((hred _ h₁).trans (heightLeFinrank _ h₁)) ((hred _ h₂).trans (heightLeFinrank _ h₂))

theorem NumberFieldOrderReductionCondition.relMulLeMulOfNonnegRight {T : Arithmetic.FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : NumberFieldOrderReductionCondition T s m dp w ε) (h : ArithmeticPowBoundExpBoundValueData T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p)
    (ζ : Ultralimits.BotStepLinesCases W T.n) (σ : ℝ) (E : G.matrixInProof_2 T.dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hred : L.ToLexCondition_3 T (submoduleDepCarrier_3 T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (r : Arithmetic.SubmoduleAtomRulesData T.ι T.V) (hr : r ∈ T.rules) :
    |RealValuedLattice.rel (L.subInProof_57 T true r.S) (L.subInProof_57 T false (r.K T.o)) -
        RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε)
            ∧
      ∀ f ∈ r.pl, |RealValuedLattice.rel (L.subInProof_57 T true r.S) (L.subInProof_57 T false f.P) -
          RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
        |RealValuedLattice.rel (L.subInProof_57 T true r.S) (L.subInProof_57 T true (.atom (.t r.z {f.ϖ} r.θ))) -
          RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤
          2 * (w * ε) := by
  have hmem := (ruleUnfold_3 T s m h).2.2 r hr
  have key := L.relMulLeMulOfNonnegRight_2 h hε hw ζ σ E y' hy' hred
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end ExplicitBounds.DepSmallCondition
