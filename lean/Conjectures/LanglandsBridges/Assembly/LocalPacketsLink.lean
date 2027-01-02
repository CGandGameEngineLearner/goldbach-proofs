import Conjectures.LanglandsBridges.Assembly.FiniteWindows
namespace LiuGlobalTransfer
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def LocalSatake : Prop := (by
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
      fixed (op R y) ∧ op R (op S y) = op S (op R y)) ∧
    (∀ (y:Y) (χ:H → ℂ), y≠0 → fixed y →
      (∀ b R, reps b R → op R y = χ b • y) → ∃ z, point χ z) ∧
    ∀ U:Submodule ℂ Y, FiniteDimensional ℂ U → U ≠ ⊥ →
      (∀ y∈U, fixed y ∧ ∀ b R, reps b R → op R y∈U) →
      ∃ (m:ℕ) (e:Fin m → Y), 0 < m ∧ LinearIndependent ℂ e ∧
        Submodule.span ℂ (Set.range e)=U ∧
        ∀ i, ∃ (χ:H → ℂ) (z:J → kˣ), point χ z ∧
          ∀ b R, reps b R →
            op R (e i) - χ b • e i ∈ Submodule.span ℂ (e '' Set.Iio i))
open scoped Pointwise in
theorem geometricLift (p : ℕ) [hp : Fact p.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (T : ValuationSubring (AlgebraicClosure F))
    (ht : T.comap (algebraMap F (AlgebraicClosure F)) = v.val) :
    Finite (IsLocalRing.ResidueField v.val) ∧
    ∃ g : T.decompositionSubgroup F, ∀ x : T,
      T.valuation ((g⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1 := by
  classical
  obtain ⟨m,_,hm,_,get,_⟩ :=
    (Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F).1 v
  obtain ⟨s,hmem,hs⟩ := get T ht
  have hg : s ∈ T.decompositionSubgroup F := by
    change s • T = T
    apply SetLike.ext
    intro x
    rw [ValuationSubring.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (hmem y).mpr hy
    · intro hx
      obtain ⟨y,rfl⟩ := s.surjective x
      exact ⟨y,(hmem y).mp hx,rfl⟩
  refine ⟨?_,⟨s,hg⟩,?_⟩
  · exact Nat.finite_of_card_ne_zero (hm.trans_ne (pow_ne_zero m Nat.card_pos.ne'))
  intro x
  have hv := hs (s.symm x.val) ((hmem _).mp (by simp))
  rw [s.apply_symm_apply] at hv
  rw [← neg_sub,Valuation.map_neg]
  exact hv
#print axioms geometricLift
def SphericalSchur : Prop := (by
  classical
  exact
    ∀ (P : Type) [DecidableEq P] (H : P → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
      (K : ∀ i, Subgroup (H i)) (v : P),
    (∀ i, IsOpen (K i : Set (H i)) ∧ IsCompact (K i : Set (H i))) →
    let A := RestrictedProduct H (fun i => (K i : Set (H i))) Filter.cofinite
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    ∀ (f : A → ℂ) (N : Submodule ℂ (A → ℂ)),
    let R := fun (i : P) (a : H i) => tr (RestrictedProduct.mulSingle K i a)
    let fixed := fun (i : P) (y : A → ℂ) => ∀ b∈K i, R i b y - y ∈ N
    let reps := fun (b : H v) (S : Finset (H v)) =>
      (∀ a∈S, a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
      ∀ a : H v, a∈DoubleCoset.doubleCoset b (K v) (K v) →
        ∃! y : ↥S, y.val⁻¹ * a∈K v
    N ≤ span f → f∉N → (∀ g∈N, ∀ a, tr a g∈N) →
    (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧
      (g∉N → span g ⊔ N = span f)) →
    (∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : Submodule ℂ (A → ℂ),
      FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y) →
    (∃ y∈span f, y∉N ∧ fixed v y) →
    (∀ b : H v, ∃ S, reps b S) →
    (∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ (H v) Y),
      let inv := fun y : Y => ∀ a∈K v, π a y=y
      let op := fun (S : Finset (H v)) (y : Y) => ∑ a∈S, π a y
      ∀ y, inv y → ∀ a b S T, reps a S → reps b T →
        inv (op S y) ∧ op S (op T y) = op T (op S y)) →
    ∃ (d : H v → ℕ) (χ : H v → ℂ),
      (∀ b S, reps b S → d b = S.card) ∧
      χ 1 = 1 ∧
      (∀ b, ∀ a∈K v, ∀ c∈K v, χ (a*b*c) = χ b) ∧
      (∀ a b S T, reps a S → reps b T →
        (∑ x∈S, ∑ y∈T, χ (x*y) / (d (x*y) : ℂ)) = χ a * χ b) ∧
      ∀ b S, reps b S → ∀ y∈span f, fixed v y →
        (∑ a∈S, R v a y) - χ b • y∈N)
theorem packetsByLocal (hs : LocalSatake) (hq : SphericalSchur) : LocalPackets := by
  classical
  unfold LocalPackets
  unfold LocalSatake at hs
  unfold SphericalSchur at hq
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hV j H K qs hj jint hH hK good top
    A rat tr span f N U sub ne inv left smooth adm
  let desc₀ := fun a:M B => sep a ∧ ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  have ed : desc (fun _ => 1) = desc₀ := by
    funext x
    apply propext
    refine and_congr_right fun _ => forall_congr' fun g => ?_
    change (1 : M B) * _ * 1 = x ↔ _
    rw [one_mul,mul_one]
    constructor
    · intro he i j
      have e := congrFun (congrFun he (σ g i)) (σ g j)
      simpa using e.symm
    · intro he
      ext i j
      simpa using (he (σ g⁻¹ i) (σ g⁻¹ j)).symm
  let loc₀ := fun v => closure {a:M (E v) | ∃ b,desc₀ b∧∀ i j,a i j=inc v (b i j)}
  have el : loc (fun _ => 1) = loc₀ := by
    unfold loc
    rw [ed]
  let good₀ := fun v:P => (∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc₀ v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
  have gl (v : P) (hq : qs v (j v)) (inert : ∀ g∈(V v).inertiaSubgroup F,C g.val) :
      good₀ v := by
    refine ⟨inert,fun g => ?_,hK v⟩
    rw [hH,← el]
    exact and_congr_right (hq.2 g)
  have hfspan : f ∈ span f := by
    apply Submodule.subset_span
    exact ⟨1,by funext x; simp [tr]⟩
  let emb := RestrictedProduct.structureMap (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  have hemb : Continuous emb := RestrictedProduct.isEmbedding_structureMap.continuous
  have near : {a | tr (emb a) f = f} ∈ nhds (1 : ∀ v, K v) := by
    have hloc := (IsLocallyConstant.iff_eventually_eq _).mp
      ((smooth f hfspan).1.comp_continuous hemb) 1
    have e1 : emb 1 = 1 := rfl
    have e2 : tr 1 f = f := by funext x; simp [tr]
    simpa only [Function.comp_apply,e1,e2,Filter.eventually_iff] using hloc
  simp only [nhds_pi, Filter.mem_pi'] at near
  obtain ⟨B₀,t,ht,hsub⟩ := near
  have tail : ∀ᶠ v in Filter.cofinite, v ∉ B₀ := by
    change {v | ¬ v ∉ B₀}.Finite
    simp
  refine ⟨show ∀ᶠ v in Filter.cofinite, v ∈ U from ?_,?_⟩
  · refine (good.and tail).mono fun v hv' => ⟨hv'.1.1,hv'.1.2,f,hfspan,ne,?_⟩
    intro b hb
    let a := RestrictedProduct.mulSingle K v b
    have ha (i:P) (hi:i ≠ v) : a i = 1 := RestrictedProduct.mulSingle_eq_of_ne K b hi
    have hk' (i:P) : a i ∈ K i := by
      by_cases hi : i = v
      · subst i; simpa [a] using hb
      · rw [ha i hi]; exact (K i).one_mem
    let y : ∀ i, K i := fun i => ⟨a i,hk' i⟩
    have fixed : tr (emb y) f = f := by
      apply hsub
      intro i hi
      rw [show y i = (1 : ∀ i, K i) i from Subtype.ext (ha i (by rintro rfl; exact hv'.2 hi))]
      exact mem_of_mem_nhds (ht i)
    change tr (RestrictedProduct.mulSingle K v b) f = f at fixed
    rw [fixed,sub_self]
    exact N.zero_mem
  suffices step : ∀ v ∈ U, ∃ z:J → kˣ,
            let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        (∃ g,fr g)∧(∃ t,unif t)∧∀ t,unif t →
        let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
        ∃ φ:H v→ ℂ,
          (∀ b e,upper b e →
            ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
          ∀ b:H v,
            let reps:=fun R:Finset (H v) =>
              (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
              ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
                ∃! y:↥R,y.val⁻¹ * a∈K v
            (∃ R,reps R)∧∀ R,reps R →
              ∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N) →
              (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N by
    choose! z h using step
    exact ⟨z,h⟩
  intro v hv
  have gv := gl v hv.1 hv.2.1

  letI : IsDiscreteValuationRing v.val := v.property
  obtain ⟨hres,fr₀⟩ := geometricLift p F v (V v) (hV v)
  haveI : CharP (RatFunc (ZMod p)) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) _) p hp.out.ne_zero
  haveI : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) _) p hp.out.ne_zero
  obtain ⟨t₀,reps₀,iwa,point,comm⟩ :=
    hs p n r F k ι v.val S w u D h G L (V v) σ τ hn eq gm lm reg op fx equiv
      pinL pinG (hV v) gv.1 (H v) (K v) gv.2.1 gv.2.2
  obtain ⟨m,χ,hcard,h1,hbi,hconv,hχ⟩ :=
    hq P (fun i => ↥(H i)) K v top f N sub ne inv smooth adm hv.2.2 reps₀
      (fun Y _ _ π => (comm Y π).1)
  obtain ⟨z,hz⟩ := point m χ hcard h1 hbi hconv
  refine ⟨z,?_⟩
  intro fr base unif
  refine ⟨fr₀,t₀,?_⟩
  intro t ht upper
  obtain ⟨φ,norm,sums⟩ := hz t ht
  refine ⟨iwa t ht,φ,norm,?_⟩
  intro b rep
  refine ⟨reps₀ b,?_⟩
  intro R hr y hy fy
  rw [sums b R hr]
  exact hχ b R hr y hy fy
#print axioms packetsByLocal
end LiuGlobalTransfer
