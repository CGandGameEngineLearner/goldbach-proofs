import Mathlib
import Conjectures.LanglandsBridges.V4LocalTwistedSatakeInjectivity
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution
import Conjectures.LanglandsBridges.RestrictedProductSimultaneousSphericalVector
import Conjectures.LanglandsBridges.V4RestrictedQuotientSphericalSchur
namespace SPX
noncomputable section
open MeasureTheory Filter Topology Set
open Conjectures.LanglandsBridges
theorem together : (by
  classical
  exact
    ∀ (P : Type) [DecidableEq P] (H : P → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
      (K : ∀ i, Subgroup (H i)) (good : P → Prop),
    (∀ i, IsOpen (K i : Set (H i)) ∧ IsCompact (K i : Set (H i))) →
    let A := RestrictedProduct H (fun i => (K i : Set (H i))) Filter.cofinite
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    ∀ (f : A → ℂ) (N : Submodule ℂ (A → ℂ)),
    let R := fun (i : P) (a : H i) => tr (RestrictedProduct.mulSingle K i a)
    let fixed := fun (i : P) (y : A → ℂ) => ∀ b∈K i, R i b y - y ∈ N
    N ≤ span f → f∉N → (∀ g∈N, ∀ a, tr a g∈N) →
    (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧
      (g∉N → span g ⊔ N = span f)) →
    (∀ᶠ v in Filter.cofinite, good v) →
    let B := {v : P | good v ∧ ∃ y∈span f,y∉N∧fixed v y}
    Bᶜ.Finite ∧
    ∃ y∈span f,y∉N∧∀ a:A,(∀ v∈B,a v∈K v)→ (∀ v∉B,a v=1)→ tr a y-y∈N) := by
  classical
  intro P dec
  have ed : dec = Classical.typeDecidableEq P := Subsingleton.elim _ _
  subst dec
  intro H _ _ _ _ K good hk A tr span f N R fixed hN hf hn hsp hg B
  let : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨fun i => (hk i).1⟩
  let U := span f
  let σ : Representation ℂ A (A → ℂ) :=
    { toFun := fun a =>
        { toFun := tr a
          map_add' := by intro _ _; rfl
          map_smul' := by intro _ _; rfl }
      map_one' := by
        ext g x
        change g (x*1) = g x
        rw [mul_one]
      map_mul' := by
        intro a b
        ext g x
        change g (x*(a*b)) = g ((x*a)*b)
        rw [mul_assoc] }
  have stable : ∀ a, U ≤ U.comap (σ a) := by
    intro a
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change σ a (tr b f) ∈ U
    have he : σ a (tr b f) = tr (a*b) f := by
      funext x
      change f ((x*a)*b) = f (x*(a*b))
      rw [mul_assoc]
    rw [he]
    exact Submodule.subset_span ⟨a*b,rfl⟩
  let ρ := σ.subrepresentation U stable
  let W := N.comap U.subtype
  have hw : ∀ a, W ≤ W.comap (ρ a) := fun a g hg => hn g.val hg a
  let V := ↥U ⧸ W
  let π : Representation ℂ A V := ρ.quotient W hw
  let q : U →ₗ[ℂ] V := W.mkQ
  have inter : ∀ a u, q (ρ a u) = π a (q u) := fun _ _ => rfl
  have zero : ∀ u : U, q u = 0 ↔ u.val ∈ N := fun _ => Submodule.Quotient.mk_eq_zero W
  have lc : ∀ u : U, IsLocallyConstant fun a => ρ a u := by
    intro u
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro z
    have he : {a | ρ a u = z} = {a | tr a u.val = z.val} := by
      ext a
      exact Subtype.ext_iff
    change IsOpen {a | ρ a u = z}
    rw [he]
    exact (hsp _ u.property).1.isOpen_fiber _
  have lcV : ∀ z : V, IsLocallyConstant fun a => π a z := by
    intro z
    obtain ⟨u,rfl⟩ := W.mkQ_surjective z
    exact (lc u).comp q
  have cyclic : ∀ z : V, z ≠ 0 → Submodule.span ℂ (Set.range fun a => π a z) = ⊤ := by
    intro z hz
    obtain ⟨u,hu⟩ := W.mkQ_surjective z
    change q u = z at hu
    subst z
    have hnot : u.val ∉ N := fun h => hz ((zero u).mpr h)
    have hu' := (hsp u.val u.property).2 hnot
    let L := Submodule.span ℂ (Set.range fun a => π a (q u))
    let Z := (L.comap q).map U.subtype
    have hle : span u.val ⊔ N ≤ Z := by
      refine sup_le (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨a,rfl⟩
        exact ⟨ρ a u, Submodule.subset_span ⟨a,rfl⟩, rfl⟩
      · intro g hg
        refine ⟨⟨g,hN hg⟩,?_,rfl⟩
        change q (⟨g,hN hg⟩ : U) ∈ L
        rw [(zero _).mpr hg]
        exact L.zero_mem
    rw [hu'] at hle
    apply top_unique
    intro t _
    obtain ⟨b,rfl⟩ := W.mkQ_surjective t
    obtain ⟨c,hc,he⟩ := hle b.property
    have hcb : c = b := Subtype.ext he
    subst c
    exact hc
  have ft : tr 1 f = f := by funext x; exact congrArg f (mul_one x)
  have hmf : f ∈ span f := Submodule.subset_span ⟨1,ft⟩
  constructor
  · change ∀ᶠ v in Filter.cofinite, v ∈ B
    let E : (∀ i, K i) → A :=
      RestrictedProduct.structureMap H (fun i => (K i : Set (H i))) Filter.cofinite
    have hE : Continuous E := RestrictedProduct.isEmbedding_structureMap.continuous
    have hl := (((hsp f hmf).1).comp_continuous hE).eventually_eq 1
    change {u : (∀ i, K i) | tr (E u) f = tr 1 f} ∈ nhds (1 : ∀ i, K i) at hl
    rw [ft, nhds_pi] at hl
    obtain ⟨F, t, ht, hsub⟩ := Filter.mem_pi'.mp hl
    filter_upwards [hg, F.finite_toSet.compl_mem_cofinite] with i hi hif
    refine ⟨hi,f,hmf,hf,?_⟩
    intro b hb
    let a := RestrictedProduct.mulSingle K i b
    have hak (j : P) : a j ∈ K j := by
      by_cases hj : j = i
      · subst j; simpa [a] using hb
      · rw [show a j = 1 from RestrictedProduct.mulSingle_eq_of_ne K b hj]
        exact (K j).one_mem
    have he : R i b f = f := by
      apply hsub (a := fun j => ⟨a j,hak j⟩)
      intro j hj
      have hji : j ≠ i := fun h => hif (h ▸ hj)
      change (⟨a j,hak j⟩ : K j) ∈ t j
      rw [show (⟨a j,hak j⟩ : K j) = (1 : ∀ i, K i) j from
        Subtype.ext (RestrictedProduct.mulSingle_eq_of_ne K b hji)]
      exact mem_of_mem_nhds (ht j)
    rw [he, sub_self]; exact N.zero_mem
  · haveI : Nontrivial V := ⟨q ⟨f,hmf⟩,0,fun h => hf ((zero _).mp h)⟩
    have hall : ∀ i ∈ B, ∃ x : V, x ≠ 0 ∧ ∀ k ∈ K i, π (RestrictedProduct.mulSingle K i k) x = x := by
      rintro i ⟨_,y,hy,hny,hyf⟩
      refine ⟨q ⟨y,hy⟩,fun h => hny ((zero _).mp h),?_⟩
      intro a ha
      rw [← inter, ← sub_eq_zero, ← map_sub, zero]
      exact hyf a ha
    obtain ⟨x,hx,hfx⟩ := (RestrictedProductSimultaneousSphericalVector P H K B V π hk lcV cyclic).mp hall
    obtain ⟨u,rfl⟩ := W.mkQ_surjective x
    refine ⟨u.val,u.property,fun h => hx ((zero u).mpr h),?_⟩
    intro a ha hb
    have he : π a (q u) = q u := hfx a ha hb
    rw [← inter, ← sub_eq_zero, ← map_sub, zero] at he
    exact he
section
open scoped Pointwise
open TMA ResearchSupport.Defs.Ramanujan IsLocalRing C3.FrobWork
variable {F : Type} [Field F] {V : ValuationSubring (B F)} {v : Place F}
lemma autCycle (g : G F) (x : B F) : ∃ n : ℕ, 0 < n ∧ (g ^ n) x = x := by
  let P := minpoly F x
  let Y := {z : B F | z ∈ P.aroots (B F)}
  have : Finite Y := (P.aroots (B F)).finite_toSet
  let f : Y → Y := fun z => ⟨g z.val,by
    obtain ⟨hne,he⟩ := Polynomial.mem_aroots.mp z.property
    exact Polynomial.mem_aroots.mpr ⟨hne,by rw [Polynomial.aeval_algHom_apply,he,map_zero]⟩⟩
  have hin : Function.Injective f := fun _ _ h => Subtype.ext (g.injective (congrArg Subtype.val h))
  let z : Y := ⟨x,Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),
    minpoly.aeval F x⟩⟩
  have he (n : ℕ) : (g ^ n) x = (f^[n] z).val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,Function.iterate_succ_apply']
  obtain ⟨n,hn,eq⟩ := hin.mem_periodicPts z
  exact ⟨n,hn,(he n).trans (congrArg Subtype.val eq)⟩

lemma preservesVal {g : G F} (hg : ∀ x ∈ V, g x ∈ V) : g ∈ V.decompositionSubgroup F := by
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change g⁻¹ x ∈ V ↔ x ∈ V
  constructor
  · intro h
    simpa using hg _ h
  intro h
  obtain ⟨n,hn,e⟩ := autCycle g x
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpow (k : ℕ) : (g^k) x ∈ V := by
    induction k with
    | zero => exact h
    | succ k ih => rw [pow_succ',AlgEquiv.mul_apply]; exact hg _ ih
  rw [pow_succ',AlgEquiv.mul_apply] at e
  exact (show (g ^ n) x = g⁻¹ x from g.eq_symm_apply.mpr e) ▸ hpow n

lemma getFrob (p : ℕ) [Fact p.Prime] [CharP F p]
    [Finite (ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val) :
    ∃ g: V.decompositionSubgroup F,∀ x:V,
      V.valuation ((g⁻¹).val x.val - x.val ^ Nat.card (ResidueField v.val)) < 1 := by
  have hp : (ringChar F).Prime := by rw [ringChar.eq F p];exact Fact.out
  obtain ⟨φ,eφ,fix⟩ := make_phi (v:=v) (A:=V) hv hp
  obtain ⟨g,hg⟩ := by_compact V φ
    (simultaneous_all V φ (fun _ hx => (hx.map φ).ne_zero) fix (fraction_all V))
  have hmem : g ∈ V.decompositionSubgroup F := by
    apply preservesVal
    intro z hz
    obtain ⟨y,hy,_⟩ := hg ⟨z,hz⟩
    exact (show y.val = g z from hy) ▸ y.property
  refine ⟨(⟨g,hmem⟩ : V.decompositionSubgroup F)⁻¹,?_⟩
  intro x
  rw [inv_inv]
  change V.valuation (g x.val - x.val ^ Nat.card (ResidueField v.val)) < 1
  obtain ⟨b,hb,eb⟩ := hg x
  rw [eφ,←map_pow] at eb
  rw [← hb]
  apply (V.valuation_lt_one_iff (b - x ^ Nat.card (ResidueField v.val))).mp
  apply (residue_eq_zero_iff _).mp
  rw [map_sub,eb,sub_self]
end
open SatakeData SatakeData.Frozen SatakeCount LiuWeyl LiuWeyl.WY
set_option maxHeartbeats 4500000 in
theorem normExists : (by
  classical
  exact
    ∀ (p n r: ℕ) [Fact p.Prime] (F k: Type) [Field F] [CharP F p]
      [Field k] [IsAlgClosed k] (ι: k ≃+* ℂ)
      (v: ValuationSubring F) [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let q := Nat.card (IsLocalRing.ResidueField v)
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ)
      (V: ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := closure {a: M E | ∃ b, desc b ∧ ∀ i j, a i j=inc (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    V.comap (algebraMap F B)=v → (∀ a∈V.inertiaSubgroup F, C a.val) →
    ∀ (H: Subgroup (M E)ˣ) (K: Subgroup H),
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    let unif := fun t:E => t∈base ∧ t ≠ 0 ∧ (∀ x∈base,
      (x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y)
    let upper := fun (t:E) (b: H) (e: X) => ∀ i j, deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let norm := fun (t:E) (y: J → kˣ) (f: H → ℂ) => ∀ b e, upper t b e →
      ∀ a∈K, f (b*a)=(∏ i, ι (y i).val ^ e i) *
        (Real.sqrt (q: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))
    let reps := fun (b: H) (R: Finset H) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a: H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y: ↥R, y.val⁻¹ * a∈K
    (∀ x, x∈H ↔ eqs x ∧ x.val∈loc) →
    (∀ x: H, x∈K ↔ ∀ i j, x.val.val i j∈O ∧ x.val.inv i j∈O) →
    ∀ z t, unif t → ∃ φ, norm t z φ) := by
  classical
  intro p n r hp F k iF hc ik hak ι v hv hvf
    I J X M pair ev T Z coord pin model B Γ q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hG hMG hML hreg hopen hfix hdual hpL hpG hvv hi
    H K base unif upper norm reps hH hK
  have hg : ∀ x, x ∈ G ↔ ICv.good S x := hG
  have hs (γ : Γ) := (hdual γ).2.1
  let v' : ResearchSupport.Defs.Ramanujan.Place F := ⟨v,hv⟩
  let : Algebra (ZMod p) (AC F) := ZMod.algebra _ _
  let α' : AC (ZMod p) →ₐ[ZMod p] AC F := IsAlgClosed.lift
  let α := α'.toRingHom
  obtain ⟨m,γ,W,η,data⟩ := LFD.construct p (ITw.finiteOverB p) α (v:=v') hvv
  have hloc : locus V σ = EnvB.Loc (EnvB.splitD F (Fin n)) σ (TMA.coeV V) :=
    DescJ.loc_unfold σ V
  have hm : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ locus V σ := hH
  rw [hloc] at hm
  obtain ⟨hfld,hint⟩ := CompletionStep.field_props data
  have hlocal := CompletionStep.local_criterion data hvv hopen hg hs hi hm
  have hcbase : (fieldBase V : Set E) = closure (Set.range (embed V)) := rfl
  let T₀ := W PowerSeries.X
  have hT : T₀ ∈ fieldBase V := by
    apply (hfld _).mpr
    refine ⟨Subfield.subset_closure (Set.mem_range_self _),?_⟩
    exact (data.act _).trans (congrArg W (PowerSeries.map_X _))
  obtain ⟨hTn,hTi⟩ := InnerFlag.is_unif (integers V) W data.sub.inj hint
    (F:=fieldBase V) (fun x hx => ((hfld _).mp hx).1) hT
  have hT₀ : unif T₀ := ⟨hT,hTn,hTi⟩
  let t := asUnit (fieldBase V) hT hTn
  obtain ⟨htd,hpu,hdec⟩ := ground_facts v (embed V) (embed_mem v V hvv)
    (fieldBase V) hcbase T₀ hT hTn hTi
  let : CharZero k := ι.toRingHom.charZero
  let : CharP (Space V) p := CharP.of_ringHom_of_ne_zero (embed V) p (Fact.out : p.Prime).ne_zero
  let j := incl V
  let θ := η.toRingHom
  let f := iterateFrobenius (AC (ZMod p)) p m
  have card : q = p ^ m := data.card
  have hq : 1 < q := lt_of_lt_of_eq data.hq card.symm
  have hfrob (z : AC F) : iterateFrobenius (AC F) p m z = z ^ q := by
    rw [iterateFrobenius_def,←card]
  have kfrob (z : AC (ZMod p)) : f z = z ^ q := by
    rw [show f = _ from rfl,iterateFrobenius_def,←card]
  have hcst (z) : W (PowerSeries.C z) = j (α z) := DFunLike.congr_fun data.base z
  have hact (z) : θ (W z) = W (PowerSeries.map f z) := data.act z
  have hinj : Function.Injective W := data.sub.inj
  let := j.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE j S G hg
  obtain ⟨hmin,hmax⟩ := lang_ring W (j.comp α) θ f q hq kfrob hcst hact hinj
  have cst : ∀ c, θ (j.comp α c) = (j.comp α) (f c) := by
    intro c
    rw [RingHom.comp_apply,←hcst,hact,PowerSeries.map_C,hcst];rfl
  let P : PlaceData (AC (ZMod p)) (Space V) n :=
    { ρ := j.comp α, f := f, g := θ, σ := σ γ, const := cst
      A := (Subfield.closure (Set.range W)).toSubring, O := (integers V).toSubring, F := fieldBase V
      fixed := hfld, fieldLang := hmax, ringLang := hint.symm ▸ hmin
      S := S, Q := Q, good := hQ
      stable := fun x he => (hQ _).mpr (twist_good S hg j (σ γ) (hs γ) θ x ((hQ _).mp he))
      H := H, C := K, local_mem := hlocal, compact_mem := hK }
  let : CharP P.F p := ⟨fun a => by
    rw [←CharP.cast_eq_zero_iff (Space V) p a,←map_natCast P.F.subtype a,
      map_eq_zero_iff P.F.subtype P.F.subtype.injective]⟩
  have hg' : SatakeData.model G w D := hMG
  have hl' : SatakeData.model L u (D.image Prod.swap) := hML
  have hr : ∀ d ∈ D, pairing d.1 h ≠ 0 := hreg
  have hf : StableDegree w P.σ h := hfix γ
  have hcov := InnerFlag.side_cover P p hg' hg hr hf (hs γ)
    α j rfl (iterateFrobenius (AC F) p m) hq hfrob kfrob (t:=t)
    htd (parameter_inv hpu) W hinj hcst hact rfl (integers V) rfl hint rfl
  have hdiag := P.diagonals hg' hg j
  have hwt (z) := InnerFlag.exists_norm P hdiag hg' htd hpu hcov (weight ι q D h z)
  intro z a ha
  obtain ⟨ha,ha',ha''⟩ := ha
  obtain ⟨had,hau,_⟩ := ground_facts v (embed V) (embed_mem v V hvv)
    (fieldBase V) hcbase a ha ha' ha''
  obtain ⟨φ,hφ⟩ := hwt z
  exact ⟨φ,InnerFlag.norm_change P hdiag had hpu hau hφ⟩
theorem multiply {H A : Type} [Group H] [Group A] {N : Submodule ℂ (A → ℂ)}
    (ρ : H →* A) (y : A → ℂ) (S T : Finset H) (a b : ℂ)
    (hN : ∀ g∈N, ∀ x, (fun u => g (u*x)) ∈ N)
    (ha : (∑ x∈S, fun u => y (u*ρ x)) - a • y ∈ N)
    (hb : (∑ t∈T, fun u => y (u*ρ t)) - b • y ∈ N) :
    (∑ x∈S, ∑ t∈T, fun u => y (u*ρ (x*t))) - (a*b) • y ∈ N := by
  have h (x : H) : (∑ t∈T, fun u => y (u*ρ (x*t))) - b • (fun u => y (u*ρ x)) ∈ N := by
    convert hN _ hb (ρ x) using 1
    ext u
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_mul, mul_assoc]
  have e := N.sum_mem (t:=S) (fun x _ => h x)
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum] at e
  have he := N.add_mem e (N.smul_mem b ha)
  rw [smul_sub,smul_smul,mul_comm b a,sub_add_sub_cancel] at he
  exact he

theorem identify {A : Type} {N : Submodule ℂ (A → ℂ)}
    {z y : A → ℂ} (hy : y ∉ N) {a b : ℂ} (ha : z - a • y ∈ N) (hb : z - b • y ∈ N) : a=b := by
  by_contra e
  have h := N.sub_mem hb ha
  rw [sub_sub_sub_cancel_left, ← sub_smul] at h
  have h' := N.smul_mem (a-b)⁻¹ h
  rw [inv_smul_smul₀ (sub_ne_zero.mpr e)] at h'
  exact hy h'

end
end SPX
open SPX Conjectures.LanglandsBridges ResearchSupport.Defs.Ramanujan

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4SphericalSourceHeckeSpectrum : (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let desc:=fun a:M B=>(∀ i j,IsSeparable F (a i j)) ∧
      ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc:=fun v=>closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ model k L u (D.image Prod.swap) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) →
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let good:=fun v:P=>(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
    (∀ᶠ v in Filter.cofinite,good v) →
    (∀ v,IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) →
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let R:=fun (v:P) (a:H v)=>tr (RestrictedProduct.mulSingle K v a)
    let fixed:=fun (v:P) (y:A→ ℂ)=>∀ b∈K v,R v b y-y∈N
    let U:={v:P | good v ∧ ∃ y∈span f,y∉N∧fixed v y}
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    Uᶜ.Finite ∧
    (∃ y∈span f,y∉N∧∀ a:A,(∀ v∈U,a v∈K v)→ (∀ v∉U,a v=1)→ tr a y-y∈N) ∧
    ∀ v∈U,
        let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        let reps:=fun (b:H v) (S:Finset (H v)) =>
          (∀ a∈S,a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
          ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
            ∃! y:↥S,y.val⁻¹ * a∈K v
        let eig:=fun (χ:H v→ ℂ) =>∀ b S,reps b S→ ∀ y∈span f,fixed v y→
          (∑ a∈S,R v a y) - χ b • y∈N
        let sat:=fun (χ:H v→ ℂ) (t:E v) (z:J→ kˣ)=>
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            b.val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
          ∃ φ:H v→ ℂ,
            (∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b S,reps b S→ (∑ y∈S,φ y)=χ b
        (∃ g,fr g)∧(∃ t,unif t)∧(∀ b,∃ S,reps b S)∧
        (∃! χ,eig χ) ∧ ∀ χ,eig χ →
          χ 1=1 ∧ (∀ a b c:H v,a∈K v→ c∈K v→ χ (a*b*c)=χ b) ∧
          (∀ a b S T₀,reps a S→ reps b T₀→ ∀ y∈span f,fixed v y→
            (∑ x∈S, ∑ t∈T₀,R v (x*t) y) - (χ a * χ b) • y∈N) ∧
          ∃ z:J→ kˣ, (∀ t,unif t→ sat χ t z) ∧
          ∀ g,fr g→ ∀ t,unif t→ ∀ w,(sat χ t w ↔
            ∃ a:L,T u w=a.val.val * T u z * act g.val a.val.inv)) := by
  classical
  intro p n r hp F k iF iA iFF ik hak ι
    I J X M pair ev T Z coord pin model B Γ P q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hG hMG hML hreg hopen hfix hdual hpL hpG hvv H K good hg hk
    A tr span f N R fixed U hN hf hs hsp hadm
  have hboth := together P (fun v => ↥(H v)) K good hk f N hN hf hs hsp hg
  refine ⟨hboth.1,hboth.2,?_⟩
  intro v hv fr base unif reps eig sat
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  have : IsDiscreteValuationRing v.val := v.property
  have hFr : ∃ g,fr g := getFrob p (v:=v) (hvv v)
  obtain ⟨⟨hi,hH,hK⟩,hY⟩ := hv
  obtain ⟨hu,hR,iw,hsol,hcomm⟩ := V4LocalSphericalCharacterRealization p n r F k ι v.val S w u D h G L (V v) σ τ
    hn hG hMG hML hreg hopen hfix hdual hpL hpG (hvv v) hi (H v) (K v) hH hK
  obtain ⟨d,χ,hd,h1,hbi,hmul,he⟩ := V4RestrictedQuotientSphericalSchur P (fun v => ↥(H v)) K v
    hk f N hN hf hs hsp hadm hY hR hcomm
  have uniq (ψ : H v → ℂ) (hψ : eig ψ) : ψ = χ := by
    funext b
    obtain ⟨y,hy,hny,hyf⟩ := hY
    obtain ⟨Y,hY⟩ := hR b
    exact identify hny (hψ b Y hY y hy hyf) (he b Y hY y hy hyf)
  refine ⟨hFr,hu,hR,⟨χ,he,uniq⟩,?_⟩
  intro ψ hψ
  obtain rfl := uniq ψ hψ
  refine ⟨h1,fun a b c ha hc => hbi b a ha c hc,?_,?_⟩
  · intro a b Y Z ha hb y hy hyf
    exact multiply (RestrictedProduct.mulSingleMonoidHom K v) y Y Z _ _ hs
      (he a Y ha y hy hyf) (he b Z hb y hy hyf)
  obtain ⟨z,hz⟩ := hsol d ψ hd h1 hbi hmul
  refine ⟨z,fun t ht => ⟨iw t ht,hz t ht⟩,?_⟩
  intro g hfr t ht z'
  obtain ⟨φ,hφ,sφ⟩ := hz t ht
  constructor
  · rintro ⟨_,φ',hφ',sφ'⟩
    apply V4LocalTwistedSatakeInjectivity p n r F k ι v.val S w u D h G L (V v) σ τ
      hn hG hMG hML hreg hopen hfix hdual hpL hpG (hvv v) hi g (H v) (K v) t z z' φ φ'
      hfr hH hK ht.1 ht.2.1 ht.2.2 (iw t ht) hφ hφ'
    exact fun b => ⟨hR b,fun Y hY => (sφ b Y hY).trans (sφ' b Y hY).symm⟩
  · intro hconj
    obtain ⟨φ',hφ'⟩ := normExists p n r F k ι v.val S w u D h G L (V v) σ τ
      hn hG hMG hML hreg hopen hfix hdual hpL hpG (hvv v) hi (H v) (K v) hH hK z' t ht
    obtain ⟨ξ,_,_,hconv,_⟩ := V4TwistedSatakeSectionConvolution p n r F k ι v.val S w u D h G L (V v) σ τ
      hn hG hMG hML hreg hopen hfix hdual hpL hpG (hvv v) hi g (H v) (K v) t z z' φ φ'
      hfr hH hK ht.1 ht.2.1 ht.2.2 (iw t ht) hφ hφ' hconj
    refine ⟨iw t ht,φ',hφ',?_⟩
    have hq : 0 < q v := Nat.card_pos
    have hQ : (Real.sqrt (q v : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
    have ha := (SatakeSection.normalized (H := H v) (w := w) (h := h) (K := K v) ι z hQ pos ht.2.1
      (iw t ht) φ hφ).1
    have hb := (SatakeSection.normalized (H := H v) (w := w) (h := h) (K := K v) ι z' hQ pos ht.2.1
      (iw t ht) φ' hφ').1
    intro b Y hY
    obtain ⟨h₁,h₂⟩ := hconv b Y hY 1
    simp only [one_mul,ha,hb,mul_one] at h₁ h₂
    exact h₂.trans (h₁.symm.trans (sφ b Y hY))
