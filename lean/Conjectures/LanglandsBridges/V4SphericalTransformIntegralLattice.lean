import Mathlib
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
namespace Sat557
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeSection LiuWeyl LiuWeyl.WN
open scoped Pointwise

open C3.FrobWork IsLocalRing in
set_option maxHeartbeats 3000000 in
lemma frob557 {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (v : C3.Place F) [Finite (IsLocalRing.ResidueField v.val)]
    (V : ValuationSubring (AlgebraicClosure F))
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val) :
    ∃ g : V.decompositionSubgroup F, ∀ x : V, V.valuation
      ((g⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1 := by
  have hp : (ringChar F).Prime := by rw [ringChar.eq F p];exact Fact.out
  obtain ⟨φ,eφ,fix⟩ := make_phi (v:=v) (A:=V) hv hp
  obtain ⟨g,hg⟩ := by_compact V φ
    (simultaneous_all V φ (fun _ hx => (hx.map φ).ne_zero) fix (fraction_all V))
  have hm : ∀ x∈V, g x ∈ V := by
    intro x hx
    obtain ⟨y,hy,_⟩ := hg ⟨x,hx⟩
    exact (show y.val = g x from hy) ▸ y.property
  have hd : g ∈ V.decompositionSubgroup F := by
    apply MulAction.mem_stabilizer_iff.mpr
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change g⁻¹ x ∈ V ↔ x ∈ V
    exact ⟨fun hx => by simpa using hm _ hx,LFD.inverseStable hm x⟩
  refine ⟨(⟨g,hd⟩ : V.decompositionSubgroup F)⁻¹,fun x => ?_⟩
  rw [inv_inv]
  obtain ⟨y,hy,ey⟩ := hg x
  change V.valuation (g x.val - x.val ^ Nat.card (ResidueField v.val)) < 1
  rw [←hy]
  let z := y - x ^ Nat.card (ResidueField v.val)
  have e : residue V z = 0 := by simp only [z,map_sub,map_pow,ey,eφ,sub_self]
  exact (V.valuation_lt_one_iff z).mp ((residue_eq_zero_iff z).mp e)

end
end Sat557

namespace LatticeJ
open SatakeData SatakeData.Frozen SatakeCount
open ResearchSupport.Defs.Ramanujan
variable {F : Type} [Field F] {v : Place F} {V : ValuationSubring (AC F)}
  {n r q : ℕ} {w : Fin n → Lattice r} {σ : AutF F →* Equiv.Perm (Fin n)}

set_option maxHeartbeats 3000000 in
lemma all_decomp (hv : V.comap (algebraMap F (AC F)) = v.val)
    (t : (fieldBase V)ˣ)
    (ht : Digits (fieldBase V) (integers V).toSubring t q)
    (hi : t.inv.val ∉ (integers V).toSubring) (e : Lattice r)
    (he : (element (fieldBase V) w e t).val ∈ locus V σ) (g : V.decompositionSubgroup F) :
    StableDegree w (σ g.val) e := by
  obtain ⟨η,hη,hγ⟩ := LFD.toComplete (v:=v) hv (g:=g.val)
    (fun z hz => (g • (⟨z,hz⟩ : V)).property)
  have hb (x : fieldBase V) : η x.val = x.val := by
    have hh : x.val ∈ closure (Set.range (embed V)) := x.property
    refine (isClosed_eq hη continuous_id).closure_subset_iff.mpr ?_ hh
    rintro _ ⟨z,rfl⟩
    change η (TMA.coeV V (algebraMap F (AC F) z)) = _
    rw [hγ,g.val.commutes]
    rfl
  intro i
  have heq (x : Mat n (Space V)) (hx : x ∈ locus V σ) :
      η (x i i) = x (σ g.val i) (σ g.val i) := by
    have h1 : Continuous (fun y : Mat n (Space V) => η (y i i)) :=
      hη.comp ((continuous_apply i).comp (continuous_apply i))
    have h2 : Continuous (fun y : Mat n (Space V) => y (σ g.val i) (σ g.val i)) :=
      (continuous_apply _).comp (continuous_apply _)
    refine (isClosed_eq h1 h2).closure_subset_iff.mpr ?_ hx
    rintro y ⟨a,⟨_,ha⟩,hy⟩
    change η (y i i) = y _ _
    rw [hy,hy,ha]
    exact hγ _
  have hm := heq _ he
  have entry (j) : (element (fieldBase V) w e t).val j j = (t ^ grade w e j).val.val := by
    exact (element_tri t w e e j j le_rfl).trans (ite_eq_left rfl)
  rw [entry,entry,hb] at hm
  have hh : (t ^ grade w e (σ g.val i)).val = (t ^ grade w e i).val := Subtype.ext hm.symm
  rw [unit_zpow_val,unit_zpow_val] at hh
  exact ht.exponent_unique hi (IntUnit.one (integers V).toSubring (fieldBase V))
    (IntUnit.one (integers V).toSubring (fieldBase V)) (by rw [hh])
end LatticeJ


namespace Spherical
open SatakeSection DoubleCoset SatakeData
variable {H k : Type} [Group H] [Field k] {K : Subgroup H} {n r : ℕ}
    {w : Fin n → Lattice r} {σ : Equiv.Perm (Fin n)}
    {X W : Type} [CommGroup X] [Group W] [Fintype W]
    {p P : H → MonoidAlgebra ℂ X} {τ : W →* MulAut X} {ht : X → ℕ} {tor : X → H}

set_option maxHeartbeats 3000000 in
lemma lin_set (sys : SphericalFamily K p P) (h : TopTerms K P τ ht tor)
    (s : Finset H)
    (hs : ∀ a∈s, ∀ b∈s, a∈doubleCoset b K K → a=b)
    (c : H → ℂ) (he : ∑ a∈s, c a • P a = 0) : ∀ a∈s, c a = 0 := by
  classical
  let j := fun a : ↥s => mk K K a.val
  have hj : Function.Injective j := by
    intro a b e
    exact Subtype.ext (hs _ a.property _ b.property
      (mem_doubleCoset.mpr (DoubleCoset.eq.mp e.symm)))
  have hi := (lin_indep sys.bi h).comp j hj
  have hz : ∑ a : ↥s, c a.val • P (j a).out = 0 := by
    have e (a : ↥s) : P (j a).out = P a.val := sys.bi _ _ (out_eq' (j a))
    simp only [e]
    exact (Finset.sum_coe_sort s (fun a => c a • P a)).trans he
  intro a ha
  exact (linearIndependent_iff'.mp hi) Finset.univ (fun u => c u.val) hz
    ⟨a,ha⟩ (Finset.mem_univ _)

set_option maxHeartbeats 3000000 in
lemma integral_eval (h : TopTerms K P τ ht tor)
    {U : Type} [CommRing U] [Algebra ℂ U]
    (f : MonoidAlgebra ℂ X →ₐ[ℂ] U) (A : Subalgebra ℂ U)
    (ha : ∀ b, f (P b) ∈ A) (x : MonoidAlgebra ℂ X) : IsIntegral A (f x) := by
  let T := MonoidAlgebra ℂ X
  let B := invAlg τ
  let ρ : W →* (T ≃ₐ[ℂ] T) := MonoidAlgebra.domCongrAut.comp τ
  let _ : MulSemiringAction W T := MulSemiringAction.compHom _ ρ
  have hi : Algebra.IsInvariant B T W := ⟨fun p h => ⟨⟨p,h⟩,rfl⟩⟩
  have hc : SMulCommClass W B T := by
    constructor
    intro w b x
    change ρ w (b.val*x) = b.val * ρ w x
    have he : ρ w b.val = b.val := b.property w
    rw [map_mul,he]
  have hint := Algebra.IsInvariant.isIntegral B T W
  have hm (b : B) : f b.val ∈ A := by
    have hb := (span261 τ P ht h.grade h.inv (fun m => ⟨tor m,h.lead m⟩) b.val).mp b.property
    have hle : Submodule.span ℂ (Set.range P) ≤ A.toSubmodule.comap f.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ha j
    exact hle hb
  let g : B →ₐ[ℂ] A := (f.comp B.val).codRestrict A hm
  exact IsIntegral.map_of_comp_eq g.toRingHom f.toRingHom rfl (hint.isIntegral x)

set_option maxHeartbeats 3000000 in
theorem transform {p P : H → MonoidAlgebra ℂ (Xi w σ)} {τ : W →* MulAut (Xi w σ)}
    {ht : Xi w σ → ℕ} {tor : Xi w σ → H}
    (sys : SphericalFamily K p P) (h : TopTerms K P τ ht tor) (ι : k ≃+* ℂ)
    (transf : H → (Fin r → kˣ) → ℂ) (he : ∀ b z, evalAt ι z (P b) = transf b z)
    (lat : Set (Lattice r)) (hlat : ∀ e, e ∈ lat ↔ StableDegree w σ e) :
    let A := Algebra.adjoin ℂ (Set.range transf)
    let mon := fun (e : Lattice r) (z : Fin r → kˣ) => ∏ i, ι (z i).val ^ e i
    (∀ s : Finset H, (∀ a∈s, ∀ b∈s, a∈doubleCoset b K K → a=b) →
      ∀ c : H → ℂ, (∀ z, (∑ b∈s, c b * transf b z)=0) → ∀ b∈s, c b=0) ∧
    A ≤ Algebra.adjoin ℂ (mon '' lat) ∧
    ∀ e∈lat, IsIntegral A (mon e) := by
  classical
  intro A mon
  let F : MonoidAlgebra ℂ (Xi w σ) →ₐ[ℂ] ((Fin r → kˣ) → ℂ) := AlgHom.pi (evalAt ι)
  have eq (x : Xi w σ) : F (MonoidAlgebra.of ℂ _ x) = mon x.toAdd.val := by
    funext z
    change evalAt ι z (MonoidAlgebra.single x 1) = _
    rw [evalAt,MonoidAlgebra.lift_single,one_smul]
    change ι (chi z x.toAdd.val).val = _
    simp [chi,mon,Units.val_zpow_eq_zpow_val]
  have hf (b : H) : F (P b) = transf b := funext (he b)
  refine ⟨?_,?_,?_⟩
  · intro s hs c hc
    apply lin_set sys h s hs c
    apply ext_t ι
    intro z
    change evalAt ι z _ = evalAt ι z _
    simp only [map_sum,map_smul,he,smul_eq_mul,hc,map_zero]
  · apply Algebra.adjoin_le
    rintro _ ⟨b,rfl⟩
    rw [←hf]
    induction P b using MonoidAlgebra.induction_on with
    | of x =>
      rw [eq]
      exact Algebra.subset_adjoin ⟨_,(hlat _).mpr x.toAdd.property,rfl⟩
    | add x y hx hy => rw [map_add];exact add_mem hx hy
    | smul c x hx => rw [map_smul];exact Subalgebra.smul_mem _ hx c
  · intro e he
    let i : Xi w σ := Multiplicative.ofAdd ⟨e,(hlat _).mp he⟩
    rw [←show F (MonoidAlgebra.of ℂ _ i) = mon e from eq i]
    exact integral_eval h F A (fun b => by rw [hf]; exact Algebra.subset_adjoin ⟨b,rfl⟩) _

end Spherical


open SatakeData SatakeData.Frozen SatakeData.Reverse SatakeCount LiuWeyl LiuWeyl.WY
set_option maxHeartbeats 4900000 in
theorem Conjectures.LanglandsBridges.V4SphericalTransformIntegralLattice : (by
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
    ∀ t, unif t → (∀ x:H, ∃ b e, upper t b e ∧ ∃ a∈K, x=b*a) →
    ∀ (R:H → Finset H) (φ:(J → kˣ) → H → ℂ),
    (∀ b, reps b (R b)) → (∀ z, norm t z (φ z)) →
    let transf := fun (b:H) (z:J → kˣ) => ∑ y∈R b, φ z y
    let A := Algebra.adjoin ℂ (Set.range transf)
    let mon := fun (e:X) (z:J → kˣ) => ∏ i, ι (z i).val ^ e i
    let lat := {e:X | ∀ g:V.decompositionSubgroup F, ∀ i, deg e (σ g.val i)=deg e i}
    (∀ s:Finset H, (∀ a∈s, ∀ b∈s, a∈DoubleCoset.doubleCoset b K K → a=b) →
      ∀ c:H → ℂ, (∀ z, (∑ b∈s, c b * transf b z)=0) → ∀ b∈s, c b=0) ∧
    A ≤ Algebra.adjoin ℂ (mon '' lat) ∧
    ∀ e∈lat, IsIntegral A (mon e)) := by
  classical
  intro p n r hp F k iF hc ik hak ι v hv hvf
    I J X M pair ev T Z coord pin model B Γ q
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hn hG hMG hML hreg hopen hfix hdual hpL hpG hvv hi
    H K base unif upper norm reps hH hK t₁ ht₁ hw₁ R φ hR hφ transf A mon lat
  have hg : ∀ x, x ∈ G ↔ ICv.good S x := hG
  have hs (γ : Γ) := (hdual γ).2.1
  let v' : ResearchSupport.Defs.Ramanujan.Place F := ⟨v,hv⟩
  obtain ⟨δ,hδ⟩ := Sat557.frob557 (p:=p) v' V hvv
  let γ := (δ⁻¹).val
  obtain ⟨m,α,W,η,data⟩ := CompletionStep.current_data p (v:=v') hvv δ⁻¹ hδ
  have hloc₀ : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ locus V σ := hH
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

  let := weyl_finite hg' P.σ (iterateFrobenius (AC F) p m)
  let := Fintype.ofFinite (weyl hg' P.σ (iterateFrobenius (AC F) p m))
  obtain ⟨C₀,Y,sys,top⟩ := P.sphere_data p hg' hl' hg hr hf (hs γ)
    α j rfl (iterateFrobenius (AC F) p m) hq hfrob kfrob (t:=t)
    htd (parameter_inv hpu) (fun x ho he => (hpu x).mp ⟨ho,he⟩) hdec hcov
    W hact hinj rfl hint (integers V) rfl ι hwt hrep hcart
  obtain ⟨ha,ha',ha''⟩ := ht₁
  obtain ⟨_,hu,_⟩ := ground_facts v (embed V) (embed_mem v V hvv)
    (fieldBase V) hcbase t₁ ha ha' ha''
  have hφ' (z) : P.normSection w h t (φ z) (weight ι q D h z) :=
    InnerFlag.norm_change P hdiag htd hu hpu (hφ z)
  have hev (b : P.H) (z) : Spherical.evalAt ι z (Y b) = transf b z := by
    rw [← sys.sum b (R b) (hR b),map_sum]
    exact Finset.sum_congr rfl (fun x _ => P.eval_freq hdiag C₀ ι (hφ' z) x)
  have hlat (e : Lattice r) : e ∈ lat ↔ StableDegree w P.σ e := by
    constructor
    · intro hh
      exact hh δ⁻¹
    intro hh
    have he := hdiag ⟨e,hh⟩ t
    have hy := ((hloc₀ _).mp he).2
    intro g
    exact LatticeJ.all_decomp (v:=v') (w:=w) (σ:=σ) hvv t htd (parameter_inv hpu) e hy g
  exact Spherical.transform sys top ι transf hev lat hlat
