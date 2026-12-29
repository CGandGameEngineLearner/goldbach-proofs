import Mathlib.Data.Set.Basic

/-!
# Reduction of quasi-split reciprocity to occurrence

Jihao Liu, liuxiv:2612.0205v2, pp. 4, 10, 16–18, 20, 27–29 and 390–391.
The seven occurrence results and the geometric and automorphic inputs to
Proposition 3.8 are hypotheses. The diagram arithmetic, dispatch and
composition, including the conditional cuspidality conclusion, are proved here.
-/

namespace Liuxiv.QuasiSplitReciprocityReduction

universe u

/- Each inductive packs the disjoint sum of its alternatives. The named maps
are introductions, and byTag eliminates to any dependent motive. The outer
pack is the only primitive constructor for each inductive. -/
inductive SimpleQuasiSplitType : Type
  | pack (code :
        (({n : ℕ // 2 ≤ n} ⊕
        ({n : ℕ // 3 ≤ n} ⊕
        {n : ℕ // 2 ≤ n})) ⊕
        ({n : ℕ // 3 ≤ n} ⊕
        ({n : ℕ // 4 ≤ n} ⊕
        {n : ℕ // 4 ≤ n}))) ⊕
        ((Bool ⊕
        (Unit ⊕
        Unit)) ⊕
        (Bool ⊕
        (Unit ⊕
        Unit))))

namespace SimpleQuasiSplitType

def typeA_split (n : ℕ) (hn : 2 ≤ n) : SimpleQuasiSplitType :=
  .pack (.inl (.inl (.inl ⟨n, hn⟩)))

def typeA_twisted (n : ℕ) (hn : 3 ≤ n) : SimpleQuasiSplitType :=
  .pack (.inl (.inl (.inr (.inl ⟨n, hn⟩))))

def typeB (n : ℕ) (hn : 2 ≤ n) : SimpleQuasiSplitType :=
  .pack (.inl (.inl (.inr (.inr ⟨n, hn⟩))))

def typeC (n : ℕ) (hn : 3 ≤ n) : SimpleQuasiSplitType :=
  .pack (.inl (.inr (.inl ⟨n, hn⟩)))

def typeD_split (n : ℕ) (hn : 4 ≤ n) : SimpleQuasiSplitType :=
  .pack (.inl (.inr (.inr (.inl ⟨n, hn⟩))))

def typeD_twisted (n : ℕ) (hn : 4 ≤ n) : SimpleQuasiSplitType :=
  .pack (.inl (.inr (.inr (.inr ⟨n, hn⟩))))

def typeD4_triality (isS3 : Bool) : SimpleQuasiSplitType :=
  .pack (.inr (.inl (.inl isS3)))

def typeG2 : SimpleQuasiSplitType :=
  .pack (.inr (.inl (.inr (.inl ()))))

def typeF4 : SimpleQuasiSplitType :=
  .pack (.inr (.inl (.inr (.inr ()))))

def typeE6 (twisted : Bool) : SimpleQuasiSplitType :=
  .pack (.inr (.inr (.inl twisted)))

def typeE7 : SimpleQuasiSplitType :=
  .pack (.inr (.inr (.inr (.inl ()))))

def typeE8 : SimpleQuasiSplitType :=
  .pack (.inr (.inr (.inr (.inr ()))))

/-- Dependent elimination by the named alternatives. These compute by reduction. -/
def byTag {motive : SimpleQuasiSplitType → Sort u} (t : SimpleQuasiSplitType)
    (typeA_split : ∀ (n : ℕ) (hn : 2 ≤ n), motive (.typeA_split n hn))
    (typeA_twisted : ∀ (n : ℕ) (hn : 3 ≤ n), motive (.typeA_twisted n hn))
    (typeB : ∀ (n : ℕ) (hn : 2 ≤ n), motive (.typeB n hn))
    (typeC : ∀ (n : ℕ) (hn : 3 ≤ n), motive (.typeC n hn))
    (typeD_split : ∀ (n : ℕ) (hn : 4 ≤ n), motive (.typeD_split n hn))
    (typeD_twisted : ∀ (n : ℕ) (hn : 4 ≤ n), motive (.typeD_twisted n hn))
    (typeD4_triality : ∀ (isS3 : Bool), motive (.typeD4_triality isS3))
    (typeG2 : motive (.typeG2))
    (typeF4 : motive (.typeF4))
    (typeE6 : ∀ (twisted : Bool), motive (.typeE6 twisted))
    (typeE7 : motive (.typeE7))
    (typeE8 : motive (.typeE8))
    : motive t :=
  match t with
  | .pack (.inl (.inl (.inl ⟨n, hn⟩))) => typeA_split n hn
  | .pack (.inl (.inl (.inr (.inl ⟨n, hn⟩)))) => typeA_twisted n hn
  | .pack (.inl (.inl (.inr (.inr ⟨n, hn⟩)))) => typeB n hn
  | .pack (.inl (.inr (.inl ⟨n, hn⟩))) => typeC n hn
  | .pack (.inl (.inr (.inr (.inl ⟨n, hn⟩)))) => typeD_split n hn
  | .pack (.inl (.inr (.inr (.inr ⟨n, hn⟩)))) => typeD_twisted n hn
  | .pack (.inr (.inl (.inl isS3))) => typeD4_triality isS3
  | .pack (.inr (.inl (.inr (.inl ())))) => typeG2
  | .pack (.inr (.inl (.inr (.inr ())))) => typeF4
  | .pack (.inr (.inr (.inl twisted))) => typeE6 twisted
  | .pack (.inr (.inr (.inr (.inl ())))) => typeE7
  | .pack (.inr (.inr (.inr (.inr ())))) => typeE8

end SimpleQuasiSplitType

inductive ReciprocityBranch : Type
  | pack (code :
        (Unit ⊕
        (Unit ⊕
        Unit)) ⊕
        ((Unit ⊕
        Unit) ⊕
        (Unit ⊕
        Unit)))

namespace ReciprocityBranch

def prop5_5 : ReciprocityBranch :=
  .pack (.inl (.inl ()))

def thm9_9 : ReciprocityBranch :=
  .pack (.inl (.inr (.inl ())))

def prop5_10 : ReciprocityBranch :=
  .pack (.inl (.inr (.inr ())))

def prop6_6 : ReciprocityBranch :=
  .pack (.inr (.inl (.inl ())))

def thm6_4_split : ReciprocityBranch :=
  .pack (.inr (.inl (.inr ())))

def thm6_4_twisted : ReciprocityBranch :=
  .pack (.inr (.inr (.inl ())))

def thm25_5 : ReciprocityBranch :=
  .pack (.inr (.inr (.inr ())))

/-- Dependent elimination by the named alternatives. These compute by reduction. -/
def byTag {motive : ReciprocityBranch → Sort u} (t : ReciprocityBranch)
    (prop5_5 : motive (.prop5_5))
    (thm9_9 : motive (.thm9_9))
    (prop5_10 : motive (.prop5_10))
    (prop6_6 : motive (.prop6_6))
    (thm6_4_split : motive (.thm6_4_split))
    (thm6_4_twisted : motive (.thm6_4_twisted))
    (thm25_5 : motive (.thm25_5))
    : motive t :=
  match t with
  | .pack (.inl (.inl ())) => prop5_5
  | .pack (.inl (.inr (.inl ()))) => thm9_9
  | .pack (.inl (.inr (.inr ()))) => prop5_10
  | .pack (.inr (.inl (.inl ()))) => prop6_6
  | .pack (.inr (.inl (.inr ()))) => thm6_4_split
  | .pack (.inr (.inr (.inl ()))) => thm6_4_twisted
  | .pack (.inr (.inr (.inr ()))) => thm25_5

end ReciprocityBranch

inductive RawClassicalTag : Type
  | pack (code :
        ({r : ℕ // 1 ≤ r} × Bool ⊕
        {r : ℕ // 1 ≤ r}) ⊕
        ({r : ℕ // 1 ≤ r} ⊕
        {r : ℕ // 3 ≤ r} × Bool))

namespace RawClassicalTag

def A (r : ℕ) (hr : 1 ≤ r) (twisted : Bool) : RawClassicalTag :=
  .pack (.inl (.inl (⟨r, hr⟩, twisted)))

def B (r : ℕ) (hr : 1 ≤ r) : RawClassicalTag :=
  .pack (.inl (.inr ⟨r, hr⟩))

def C (r : ℕ) (hr : 1 ≤ r) : RawClassicalTag :=
  .pack (.inr (.inl ⟨r, hr⟩))

def D (r : ℕ) (hr : 3 ≤ r) (twisted : Bool) : RawClassicalTag :=
  .pack (.inr (.inr (⟨r, hr⟩, twisted)))

/-- Dependent elimination by the named alternatives. These compute by reduction. -/
def byTag {motive : RawClassicalTag → Sort u} (t : RawClassicalTag)
    (A : ∀ (r : ℕ) (hr : 1 ≤ r) (twisted : Bool), motive (.A r hr twisted))
    (B : ∀ (r : ℕ) (hr : 1 ≤ r), motive (.B r hr))
    (C : ∀ (r : ℕ) (hr : 1 ≤ r), motive (.C r hr))
    (D : ∀ (r : ℕ) (hr : 3 ≤ r) (twisted : Bool), motive (.D r hr twisted))
    : motive t :=
  match t with
  | .pack (.inl (.inl (⟨r, hr⟩, twisted))) => A r hr twisted
  | .pack (.inl (.inr ⟨r, hr⟩)) => B r hr
  | .pack (.inr (.inl ⟨r, hr⟩)) => C r hr
  | .pack (.inr (.inr (⟨r, hr⟩, twisted))) => D r hr twisted

end RawClassicalTag

def SimpleQuasiSplitType.branch (t : SimpleQuasiSplitType) : ReciprocityBranch :=
  t.byTag (motive := fun _ => ReciprocityBranch)
    (fun _ _ => .prop5_5) (fun _ _ => .thm9_9)
    (fun _ _ => .prop5_10) (fun _ _ => .prop6_6)
    (fun _ _ => .thm6_4_split) (fun _ _ => .thm6_4_twisted)
    (fun _ => .thm25_5) .thm25_5 .thm25_5 (fun _ => .thm25_5) .thm25_5 .thm25_5

def SimpleQuasiSplitType.isClassical (t : SimpleQuasiSplitType) : Bool :=
  t.byTag (motive := fun _ => Bool)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (fun _ => false) false false (fun _ => false) false false

def SimpleQuasiSplitType.diagramAutOrder (t : SimpleQuasiSplitType) : ℕ :=
  t.byTag (motive := fun _ => ℕ)
    (fun n _ => if n = 2 then 1 else 2) (fun _ _ => 2)
    (fun _ _ => 1) (fun _ _ => 1)
    (fun n _ => if n = 4 then 6 else 2) (fun n _ => if n = 4 then 6 else 2)
    (fun _ => 6) 1 1 (fun _ => 2) 1 1

def SimpleQuasiSplitType.deltaOrder (t : SimpleQuasiSplitType) : ℕ :=
  t.byTag (motive := fun _ => ℕ)
    (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 1)
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2)
    (fun isS3 => if isS3 then 6 else 3) 1 1 (fun twisted => if twisted then 2 else 1) 1 1

theorem SimpleQuasiSplitType.diagramAutOrder_pos (t : SimpleQuasiSplitType) :
    0 < t.diagramAutOrder := by
  cases t using SimpleQuasiSplitType.byTag with
  | typeA_split n _ => change 0 < if n = 2 then 1 else 2; split <;> decide
  | typeD_split n _ | typeD_twisted n _ => change 0 < if n = 4 then 6 else 2; split <;> decide
  | typeA_twisted _ _ | typeE6 _ => exact Nat.zero_lt_succ 1
  | typeD4_triality _ => exact Nat.zero_lt_succ 5
  | _ => exact Nat.zero_lt_succ 0

theorem SimpleQuasiSplitType.deltaOrder_dvd_diagramAutOrder (t : SimpleQuasiSplitType) :
    t.deltaOrder ∣ t.diagramAutOrder := by
  cases t using SimpleQuasiSplitType.byTag with
  | typeD4_triality b | typeE6 b => cases b <;> decide
  | typeA_split n _ => change 1 ∣ if n = 2 then 1 else 2; split <;> decide
  | typeD_split n _ => change 1 ∣ if n = 4 then 6 else 2; split <;> decide
  | typeD_twisted n _ => change 2 ∣ if n = 4 then 6 else 2; split <;> decide
  | _ => exact ⟨1, rfl⟩

theorem SimpleQuasiSplitType.isClassical_iff_branch_ne_thm25_5 (t : SimpleQuasiSplitType) :
    t.isClassical = true ↔ t.branch ≠ .thm25_5 := by
  let classicalBranch (b : ReciprocityBranch) : Bool :=
    b.byTag (motive := fun _ => Bool) true true true true true true false
  have hc : t.isClassical = classicalBranch t.branch := by
    cases t using SimpleQuasiSplitType.byTag <;> rfl
  rw [hc]
  generalize t.branch = b
  constructor
  · intro h e
    rw [e] at h
    exact Bool.false_ne_true h
  · intro h
    cases b using ReciprocityBranch.byTag <;> first | rfl | exact (h rfl).elim

/-- The A-index is the matrix size, one more than the rank. A₁ has no twist. -/
def normalizeClassicalTag (tag : RawClassicalTag) : SimpleQuasiSplitType :=
  tag.byTag (motive := fun _ => SimpleQuasiSplitType)
    (fun r hr t =>
      if h : t = true ∧ 2 ≤ r then .typeA_twisted (r+1) (by omega)
      else .typeA_split (r+1) (by omega))
    (fun r _ => if h : 2 ≤ r then .typeB r h else .typeA_split 2 le_rfl)
    (fun r _ =>
      if h : 3 ≤ r then .typeC r h
      else if r = 2 then .typeB 2 le_rfl else .typeA_split 2 le_rfl)
    (fun r _ t =>
      if h : 4 ≤ r then
        if t then .typeD_twisted r h else .typeD_split r h
      else if t then .typeA_twisted 4 (by decide) else .typeA_split 4 (by decide))

theorem normalizeClassicalTag_isClassical (tag : RawClassicalTag) :
    (normalizeClassicalTag tag).isClassical = true := by
  cases tag using RawClassicalTag.byTag <;>
    simp only [normalizeClassicalTag, RawClassicalTag.byTag, RawClassicalTag.A,
      RawClassicalTag.B, RawClassicalTag.C, RawClassicalTag.D] <;> split_ifs <;> rfl

theorem normalizeClassicalTag_low_rank_identities :
    normalizeClassicalTag (.B 1 (le_refl 1)) = .typeA_split 2 (le_refl 2) ∧
    normalizeClassicalTag (.C 1 (le_refl 1)) = .typeA_split 2 (le_refl 2) ∧
    normalizeClassicalTag (.C 2 (by decide)) = .typeB 2 (le_refl 2) ∧
    normalizeClassicalTag (.D 3 (le_refl 3) false) = .typeA_split 4 (by decide) ∧
    normalizeClassicalTag (.D 3 (le_refl 3) true) = .typeA_twisted 4 (by decide) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

structure Part2ClassicalHypotheses {SimpleTriple : Type*}
    (groupType : SimpleTriple → SimpleQuasiSplitType)
    (Occurrence : SimpleTriple → Prop) : Prop where
  hProp5_5 : ∀ x, (groupType x).branch = .prop5_5 → Occurrence x
  hThm9_9 : ∀ x, (groupType x).branch = .thm9_9 → Occurrence x
  hProp5_10 : ∀ x, (groupType x).branch = .prop5_10 → Occurrence x
  hProp6_6 : ∀ x, (groupType x).branch = .prop6_6 → Occurrence x
  hThm6_4_split : ∀ x, (groupType x).branch = .thm6_4_split → Occurrence x
  hThm6_4_twisted : ∀ x, (groupType x).branch = .thm6_4_twisted → Occurrence x

structure Part5ExceptionalHypotheses {SimpleTriple : Type*}
    (groupType : SimpleTriple → SimpleQuasiSplitType)
    (Occurrence : SimpleTriple → Prop) : Prop where
  hThm25_5 : ∀ x, (groupType x).branch = .thm25_5 → Occurrence x

theorem occurrence_classical_of_part2 {SimpleTriple : Type*}
    (groupType : SimpleTriple → SimpleQuasiSplitType)
    (Occurrence : SimpleTriple → Prop)
    (hPart2 : Part2ClassicalHypotheses groupType Occurrence)
    (x : SimpleTriple) (hclass :
    (groupType x).isClassical = true) : Occurrence x := by
  generalize h : (groupType x).branch = b
  cases b using ReciprocityBranch.byTag with
  | prop5_5 => exact hPart2.hProp5_5 x h
  | thm9_9 => exact hPart2.hThm9_9 x h
  | prop5_10 => exact hPart2.hProp5_10 x h
  | prop6_6 => exact hPart2.hProp6_6 x h
  | thm6_4_split => exact hPart2.hThm6_4_split x h
  | thm6_4_twisted => exact hPart2.hThm6_4_twisted x h
  | thm25_5 => exact ((SimpleQuasiSplitType.isClassical_iff_branch_ne_thm25_5 _).mp hclass h).elim

theorem theorem25_6_of_type_cases {SimpleTriple : Type*}
    (groupType : SimpleTriple → SimpleQuasiSplitType)
    (Occurrence : SimpleTriple → Prop)
    (hPart2 : Part2ClassicalHypotheses groupType Occurrence)
    (hPart5 : Part5ExceptionalHypotheses groupType Occurrence) : ∀ x : SimpleTriple, Occurrence x := by
  intro x
  by_cases hx : (groupType x).branch = .thm25_5
  · exact hPart5.hThm25_5 x hx
  · exact occurrence_classical_of_part2 groupType Occurrence hPart2 x
      ((SimpleQuasiSplitType.isClassical_iff_branch_ne_thm25_5 _).mpr hx)

/-- All input types represent objects satisfying their ambient conditions.
In particular a simple triple includes its open set, possibly the entire curve.
The induced class incorporates the degree of the place. The two remaining
conditions on the parameter in Proposition 2.6 are used through Proposition 2.7. -/
structure QuasiSplitReductionData
    (Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*) where
  isFullLevi : GroupH → LeviM → Prop
  goodPlaces : GroupH → ParamH → Set Place
  centralizerFiniteModCenter : GroupH → ParamH → Prop
  paramClassH : GroupH → ParamH → Place → Satake
  paramClassM : LeviM → ParamM → Place → Satake
  inducedClass : GroupH → LeviM → TwistB → Place → Satake → Satake
  HSpherical : GroupH → RepH → Place → Prop
  MSpherical : LeviM → RepM → Place → Prop
  HCuspidal : GroupH → RepH → Prop
  MCuspidal : LeviM → RepM → Prop
  satakeH : GroupH → RepH → Place → Satake
  satakeM : LeviM → RepM → Place → Satake
  simpleType : SimpleTriple → SimpleQuasiSplitType
  occurrence : SimpleTriple → Prop
  validLeviData : GroupH → ParamH → LeviM → ParamM → Prop
  finiteAbelianImage : LeviM → ParamM → Prop
  semisimpleIdentityComponent : LeviM → ParamM → Prop
  minimalCentralizer : LeviM → ParamM → Prop
  prop2_6 : ∀ H ρ, ∃ M σ b, validLeviData H ρ M σ ∧
    finiteAbelianImage M σ ∧ semisimpleIdentityComponent M σ ∧ minimalCentralizer M σ ∧
    (centralizerFiniteModCenter H ρ → isFullLevi H M) ∧
    ∀ v ∈ goodPlaces H ρ, paramClassH H ρ v = inducedClass H M b v (paramClassM M σ v)
  simpleFactors : GroupH → ParamH → LeviM → ParamM → Set SimpleTriple
  factorConditions : SimpleTriple → Prop
  prop2_7 : ∀ H ρ M σ, validLeviData H ρ M σ →
    semisimpleIdentityComponent M σ → minimalCentralizer M σ →
    ∀ x ∈ simpleFactors H ρ M σ, factorConditions x
  prop3_3 : ∀ H ρ M σ, validLeviData H ρ M σ →
    finiteAbelianImage M σ →
    (∀ x ∈ simpleFactors H ρ M σ, factorConditions x ∧ occurrence x) →
    ∃ π : RepM, MCuspidal M π ∧
      ∀ v ∈ goodPlaces H ρ, MSpherical M π v ∧ satakeM M π v = paramClassM M σ v
  prop3_7 : ∀ H ρ M σ (π : RepM), validLeviData H ρ M σ → MCuspidal M π →
    (∀ v ∈ goodPlaces H ρ, MSpherical M π v ∧ satakeM M π v = paramClassM M σ v) →
    ∀ b, ∃ Pi : RepH, (isFullLevi H M → HCuspidal H Pi) ∧
      ∀ v ∈ goodPlaces H ρ, HSpherical H Pi v ∧
        satakeH H Pi v = inducedClass H M b v (paramClassM M σ v)

theorem proposition3_8
    {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*}
    (ctx : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake)
    (H : GroupH) (ρ : ParamH)
    (hocc : ∀ M σ, ∀ x ∈ ctx.simpleFactors H ρ M σ, ctx.occurrence x) :
    ∃ Pi : RepH,
    (ctx.centralizerFiniteModCenter H ρ → ctx.HCuspidal H Pi) ∧
      (∀ v ∈ ctx.goodPlaces H ρ, ctx.HSpherical H Pi v ∧ ctx.satakeH H Pi v = ctx.paramClassH H ρ v) := by
  obtain ⟨M, σ, b, hdata, hfin, hss, hmin, hfull, heq⟩ := ctx.prop2_6 H ρ
  have hfac := ctx.prop2_7 H ρ M σ hdata hss hmin
  obtain ⟨π, hcusp, hloc⟩ := ctx.prop3_3 H ρ M σ hdata hfin
    (fun x hx => ⟨hfac x hx, hocc M σ x hx⟩)
  obtain ⟨Pi, hcus, hind⟩ := ctx.prop3_7 H ρ M σ π hdata hcusp hloc b
  refine ⟨Pi, fun h => hcus (hfull h), ?_⟩
  intro v hv
  exact ⟨(hind v hv).1, (hind v hv).2.trans (heq v hv).symm⟩

theorem theorem1_3_of_branches
    {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*}
    (ctx : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake)
    (hPart2 : Part2ClassicalHypotheses ctx.simpleType ctx.occurrence)
    (hPart5 : Part5ExceptionalHypotheses ctx.simpleType ctx.occurrence)
    (H : GroupH) (ρ : ParamH) :
    ∃ Pi : RepH,
    (ctx.centralizerFiniteModCenter H ρ → ctx.HCuspidal H Pi) ∧
      (∀ v ∈ ctx.goodPlaces H ρ, ctx.HSpherical H Pi v ∧ ctx.satakeH H Pi v = ctx.paramClassH H ρ v) :=
  proposition3_8 ctx H ρ fun _ _ x _ =>
    theorem25_6_of_type_cases ctx.simpleType ctx.occurrence hPart2 hPart5 x

theorem classical_reciprocity_of_part2
    {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*}
    (ctx : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake)
    (hPart2 : Part2ClassicalHypotheses ctx.simpleType ctx.occurrence)
    (H : GroupH) (ρ : ParamH)
    (hAllClassical : ∀ M σ, ∀ x ∈ ctx.simpleFactors H ρ M σ,
    (ctx.simpleType x).isClassical = true) :
    ∃ Pi : RepH,
    (ctx.centralizerFiniteModCenter H ρ → ctx.HCuspidal H Pi) ∧
      (∀ v ∈ ctx.goodPlaces H ρ, ctx.HSpherical H Pi v ∧ ctx.satakeH H Pi v = ctx.paramClassH H ρ v) :=
  proposition3_8 ctx H ρ fun M σ x hx =>
    occurrence_classical_of_part2 ctx.simpleType ctx.occurrence hPart2 x
      (hAllClassical M σ x hx)

/-- The two places have different local classes. The parameter selects the
Levi, and the twist flips the second coordinate simultaneously at both places.
The input with full Levi uses triality, the other input uses twisted D₅. -/
def modelReductionData :
    QuasiSplitReductionData Bool Bool Bool Bool Bool Bool Bool Bool
      (Bool × Bool × Bool) (Bool × Bool) where
  isFullLevi := fun _ m => m = true
  goodPlaces := fun _ _ => Set.univ
  centralizerFiniteModCenter := fun _ ρ => ρ = true
  paramClassH := fun H ρ v => (H, ρ != v)
  paramClassM := fun _ σ v => (σ, v)
  inducedClass := fun _ _ b _ t => (t.1, b != t.2)
  HSpherical := fun H Pi _ => Pi.1 = H
  MSpherical := fun _ _ _ => True
  HCuspidal := fun _ Pi => Pi.2.2 = true
  MCuspidal := fun _ _ => True
  satakeH := fun _ Pi v => (Pi.1, Pi.2.1 != v)
  satakeM := fun _ π v => (π, v)
  simpleType := fun x =>
    if x then .typeD4_triality true else .typeD_twisted 5 (by decide)
  occurrence := fun x => ∃ z : Bool, (!z) = x
  validLeviData := fun H ρ m σ => m = ρ ∧ σ = H
  finiteAbelianImage := fun _ _ => True
  semisimpleIdentityComponent := fun _ _ => True
  minimalCentralizer := fun _ _ => True
  prop2_6 := fun H ρ =>
    ⟨ρ, H, ρ, ⟨rfl, rfl⟩, trivial, trivial, trivial, id, fun _ _ => rfl⟩
  simpleFactors := fun _ ρ _ _ => {ρ}
  factorConditions := fun x => x = true ∨ x = false
  prop2_7 := by
    intro H ρ M σ hdata hss hmin x hx
    cases x <;> simp
  prop3_3 := fun _ _ _ σ _ _ _ => ⟨σ, trivial, fun _ _ => ⟨trivial, rfl⟩⟩
  prop3_7 := fun _ _ M σ _ hd _ _ b =>
    ⟨(σ, b, M), id, fun _ _ => ⟨hd.2, rfl⟩⟩

theorem model_cuspidal_and_noncuspidal :
    let D := modelReductionData
    (D.simpleType true).isClassical = false ∧
    (D.simpleType false).isClassical = true ∧
    (∃ Pi, D.HCuspidal false Pi ∧ ∀ v ∈ D.goodPlaces false true,
      D.HSpherical false Pi v ∧ D.satakeH false Pi v = D.paramClassH false true v) ∧
    (∃ Pi, ¬ D.HCuspidal true Pi ∧ ∀ v ∈ D.goodPlaces true false,
      D.HSpherical true Pi v ∧ D.satakeH true Pi v = D.paramClassH true false v) := by
  intro D
  have ho (x : Bool) : D.occurrence x := ⟨!x, Bool.not_not _⟩
  have hc : Part2ClassicalHypotheses D.simpleType D.occurrence :=
    ⟨fun x _ => ho x, fun x _ => ho x, fun x _ => ho x,
     fun x _ => ho x, fun x _ => ho x, fun x _ => ho x⟩
  have he : Part5ExceptionalHypotheses D.simpleType D.occurrence :=
    ⟨fun x _ => ho x⟩
  obtain ⟨Pi, hcus, hsat⟩ := theorem1_3_of_branches D hc he false true
  exact ⟨rfl, rfl, ⟨Pi, hcus rfl, hsat⟩,
    ⟨(true, false, false), Bool.false_ne_true, fun _ _ => ⟨rfl, rfl⟩⟩⟩

end Liuxiv.QuasiSplitReciprocityReduction
