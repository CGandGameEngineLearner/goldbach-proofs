import Mathlib
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization.Cartan
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization.Spectrum

open SatakeData SatakeData.Frozen SatakeCount LiuWeyl LiuWeyl.WY
set_option maxHeartbeats 4500000 in
theorem Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization : (by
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
    let point := fun (χ:H → ℂ) (z:J → kˣ) => ∀ t, unif t →
      ∃ φ:H → ℂ, norm t z φ ∧ ∀ b R, reps b R → (∑ y∈R, φ y) = χ b
    (∃ t, unif t) ∧ (∀ b:H, ∃ R, reps b R) ∧
    (∀ t, unif t → ∀ x:H, ∃ b e, upper t b e ∧ ∃ a∈K, x=b*a) ∧
    (∀ (d:H → ℕ) (χ:H → ℂ),
      (∀ b R, reps b R → d b=R.card) → χ 1=1 →
      (∀ b, ∀ a∈K, ∀ c∈K, χ (a*b*c) = χ b) →
      (∀ a b R S, reps a R → reps b S →
        (∑ x∈R, ∑ y∈S, χ (x*y) / (d (x*y):ℂ)) = χ a * χ b) →
      ∃ z, point χ z) ∧
    ∀ (Y:Type) [AddCommGroup Y] [Module ℂ Y] (π:Representation ℂ H Y),
    let fixed := fun y:Y => ∀ a∈K, π a y=y
    let op := fun (R:Finset H) (y:Y) => ∑ a∈R, π a y
    (∀ y, fixed y → ∀ a b R S, reps a R → reps b S →
      fixed (op R y) ∧ op R (op S y) = op S (op R y))) := by
  classical
  intro p n r hp F k iF hc ik hak ι v hv hvf
    I J X M pair ev T Z coord pin model B Γ q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hG hMG hML hreg hopen hfix hdual hpL hpG hvv hi
    H K base unif upper norm reps hH hK point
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
  have hcart := InnerFlag.geom_cartan P p m data.hq
    (fun z => by rw [show P.f = iterateFrobenius (AC (ZMod p)) p m from rfl,iterateFrobenius_def]) α j W hinj hcst hact rfl hint
    (integers V) rfl hg' hl' hg (hs γ) (τ:=τ γ) (hdual γ).2.2.2.1 hr hf t rfl (parameter_inv hpu)
  have hrep := Spherical.local_reps P hq kfrob W hinj hact rfl hint
  have hdiag := P.diagonals hg' hg j
  have hwt (z) := InnerFlag.exists_norm P hdiag hg' htd hpu hcov (weight ι q D h z)
  obtain ⟨sol,comm⟩ := P.solve_sphere p hg' hl' hg hr hf (hs γ)
    α j rfl (iterateFrobenius (AC F) p m) hq hfrob kfrob (t:=t)
    htd (parameter_inv hpu) (fun x ho he => (hpu x).mp ⟨ho,he⟩) hdec hcov
    W hact hinj rfl hint (integers V) rfl ι hwt hrep hcart
  refine ⟨⟨T₀,hT₀⟩,hrep,?_,?_,comm⟩
  · rintro a ⟨ha,ha',ha''⟩
    obtain ⟨_,hu,_⟩ := ground_facts v (embed V) (embed_mem v V hvv)
      (fieldBase V) hcbase a ha ha' ha''
    exact InnerFlag.cover_change P hdiag htd hpu hu hcov
  · intro d χ hd h1 h2 h3
    obtain ⟨z,φ,hφ,hb⟩ := sol d χ hd h1 h2 h3
    refine ⟨z,?_⟩
    rintro a ⟨ha,ha',ha''⟩
    obtain ⟨had,hau,_⟩ := ground_facts v (embed V) (embed_mem v V hvv)
      (fieldBase V) hcbase a ha ha' ha''
    exact ⟨φ,InnerFlag.norm_change P hdiag had hpu hau hφ,hb⟩
