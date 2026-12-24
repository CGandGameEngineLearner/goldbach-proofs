import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusZeroOpen

/- OurProof L-center-manuscripts-pointed-chart-encode, based on Taoyu Zhu,
Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely Generated
Subrings, §4 (GFRIEND-Eunha-Yuju @ 53bd725dcc).

The chart construction below uses rational expressions on the common
function field. We use PlaneG0.plane_kernel from PlaneGenusZeroOpen, by
@yuukiyuri-code in CGandGameEngineLearner/goldbach-proofs,
sub_0774c5ee39de81dccbc1bb65bfd015b2, commit
a92c3a156e93000e947211a7903dc45f3e3749e4. Its PlaneG0.rational_irred
also suggests the same unit-reflection argument over a general field. -/

namespace PT25
open MvPolynomial
abbrev M (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Pt (K : Type) := Fin 2 → K
variable {K : Type} [Field K]

structure Chart (K : Type) [Field K] where
  num : Fin 2 → M K
  den : M K

namespace Chart
variable {F : Type} [Field F] [Algebra K F]

def good (c : Chart K) (z : Pt F) : Prop := aeval z c.den ≠ 0
noncomputable def act (c : Chart K) (z : Pt F) : Pt F :=
  fun i => aeval z (c.num i) / aeval z c.den

lemma realize (x y : Pt F) (h : IntermediateField.adjoin K (Set.range x) = ⊤) :
    ∃ c : Chart K, c.good x ∧ c.act x = y := by
  have pick (i : Fin 2) : ∃ p q : M K, aeval x q ≠ 0 ∧ aeval x p = y i * aeval x q := by
    by_cases hy : y i = 0
    · exact ⟨0,1,by simp,by simp [hy]⟩
    obtain ⟨p,q,hpq⟩ := (IntermediateField.mem_adjoin_range_iff K x (y i)).mp
      (by rw [h]; trivial)
    have hq : aeval x q ≠ 0 := fun he => hy (by simpa [he] using hpq)
    exact ⟨p,q,hq,((eq_div_iff hq).mp hpq).symm⟩
  choose p q hq hp using pick
  let c : Chart K := ⟨![p 0 * q 1, p 1 * q 0],q 0 * q 1⟩
  have hn : aeval x c.den ≠ 0 := by
    change aeval x (q 0 * q 1) ≠ 0
    rw [map_mul]
    exact mul_ne_zero (hq 0) (hq 1)
  refine ⟨c,hn,funext fun i => (div_eq_iff hn).mpr ?_⟩
  fin_cases i <;> simp [c,hp] <;> ring

/-- Clear denominators uniformly for any field where the chart is defined. -/
lemma pull (c : Chart K) (r : M K) :
    ∃ p q : M K, ∀ {T : Type} [Field T] [Algebra K T] (z : Pt T), c.good z →
      aeval z q ≠ 0 ∧ aeval z p = aeval z q * aeval (c.act z) r := by
  induction r using MvPolynomial.induction_on with
  | C b =>
    refine ⟨C b,1,?_⟩
    intro T _ _ z _
    simp
  | add r t hr ht =>
    obtain ⟨p,q,hp⟩ := hr
    obtain ⟨s,v,hs⟩ := ht
    refine ⟨p*v+q*s,q*v,?_⟩
    intro T _ _ z hz
    obtain ⟨hq,he⟩ := hp z hz
    obtain ⟨hv,hf⟩ := hs z hz
    rw [map_mul,map_add,map_mul,map_mul,map_add,he,hf]
    exact ⟨mul_ne_zero hq hv,by ring⟩
  | mul_X r i hr =>
    obtain ⟨p,q,hp⟩ := hr
    refine ⟨p*c.num i,q*c.den,?_⟩
    intro T _ _ z hz
    obtain ⟨hq,he⟩ := hp z hz
    rw [map_mul,map_mul,map_mul,aeval_X,he]
    have hn : aeval z c.den ≠ 0 := hz
    refine ⟨mul_ne_zero hq hn,?_⟩
    simp only [act]
    field_simp

def both (c d : Chart K) (z : Pt F) : Prop := c.good z ∧ d.good (c.act z)

lemma shrink (c d : Chart K) :
    ∃ C : Chart K, ∀ {T : Type} [Field T] [Algebra K T] (z : Pt T),
      (C.good z ↔ c.both d z) ∧ (C.good z → C.act z = c.act z) := by
  obtain ⟨p,q,hp⟩ := c.pull d.den
  refine ⟨⟨fun i => c.num i * p,c.den * p⟩,?_⟩
  intro T _ _ z
  simp only [good, both, map_mul, ne_eq, mul_eq_zero, not_or]
  constructor
  · refine ⟨fun ⟨h,h'⟩ => ⟨h,?_⟩,fun ⟨h,h'⟩ => ⟨h,?_⟩⟩
    · intro hz
      exact h' (by rw [(hp z h).2,hz,mul_zero])
    · rw [(hp z h).2]
      exact mul_ne_zero (hp z h).1 h'
  · rintro ⟨_,hn⟩
    funext i
    simp only [act,map_mul]
    exact mul_div_mul_right _ _ hn

lemma transport (c d : Chart K) (f g : M K) (x : Pt F)
    (ker : ∀ r : M K, aeval x r = 0 → f ∣ r)
    (hx : c.both d x) (hg : aeval (c.act x) g = 0) (he : d.act (c.act x) = x)
    {T : Type} [Field T] [Algebra K T] (z : Pt T)
    (hf : aeval z f = 0) (hz : c.both d z) :
    aeval (c.act z) g = 0 ∧ d.act (c.act z) = z := by
  have transfer (r : M K) (hr : aeval x r = 0) : aeval z r = 0 := by
    obtain ⟨t,ht⟩ := ker r hr
    rw [ht,map_mul,hf,zero_mul]
  constructor
  · obtain ⟨p,q,hp⟩ := c.pull g
    have h := transfer p (by rw [(hp x hx.1).2,hg,mul_zero])
    rw [(hp z hz.1).2] at h
    exact (mul_eq_zero.mp h).resolve_left (hp z hz.1).1
  · funext i
    obtain ⟨p,q,hp⟩ := c.pull (d.num i)
    obtain ⟨s,v,hs⟩ := c.pull d.den
    have hh : aeval (c.act x) (d.num i) = x i * aeval (c.act x) d.den :=
      (div_eq_iff hx.2).mp (congrFun he i)
    have h := transfer (p*v - X i * s * q) (by
      rw [map_sub,map_mul,map_mul,map_mul,aeval_X,(hp x hx.1).2,(hs x hx.1).2,hh]
      ring)
    apply (div_eq_iff hz.2).mpr
    rw [map_sub,map_mul,map_mul,map_mul,aeval_X,(hp z hz.1).2,(hs z hz.1).2] at h
    apply mul_left_cancel₀ (mul_ne_zero (hp z hz.1).1 (hs z hz.1).1)
    linear_combination h

end Chart

lemma point {F : Type} [Field F] [Algebra K F] {T : Type} [Field T] [Algebra K T]
    [IsAlgClosed T] (x : Pt F) (f : M K) (c : Chart K) (hf : aeval x f = 0)
    (hc : c.good x) : ∃ z : Pt T, aeval z f = 0 ∧ c.good z := by
  by_contra! h
  let I := Ideal.span ({f} : Set (M K))
  have hr : c.den ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := T)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    exact not_not.mp (h z (hz f (Ideal.subset_span (by simp))))
  obtain ⟨n,hn⟩ := hr
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hn
  have he := congrArg (aeval x) hd
  rw [map_pow,map_mul,hf,zero_mul] at he
  exact pow_ne_zero _ hc he



lemma reflect_irred (f : M K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f)) :
    Irreducible f := by
  let j := algebraMap K (AlgebraicClosure K)
  have reflect (p : M K) (hp : IsUnit (MvPolynomial.map j p)) : IsUnit p := by
    obtain ⟨h₁,h₂⟩ := isUnit_iff_totalDegree_of_isReduced.mp hp
    rw [coeff_map,isUnit_iff_ne_zero,map_ne_zero_iff _ j.injective] at h₁
    rw [totalDegree_eq_zero_iff_eq_C,coeff_map,← map_C] at h₂
    exact isUnit_iff_eq_C_of_isReduced.mpr
      ⟨_,isUnit_iff_ne_zero.mpr h₁,map_injective j j.injective h₂⟩
  refine ⟨fun hu => hi.not_isUnit (hu.map _), fun a b he => ?_⟩
  rw [he,map_mul] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (reflect a) (reflect b)

lemma inverse {F : Type} [Field F] [Algebra K F]
    {T : Type} [Field T] [Algebra K T] [IsAlgClosed T]
    (x y : Pt F) (f g : M K)
    (gh : IntermediateField.adjoin K (Set.range x) = ⊤)
    (gh' : IntermediateField.adjoin K (Set.range y) = ⊤)
    (hf : aeval x f = 0) (hg : aeval y g = 0)
    (ker : ∀ r : M K, aeval x r = 0 → f ∣ r)
    (ker' : ∀ r : M K, aeval y r = 0 → g ∣ r) :
    ∃ C D : Chart K,
      (∃ z : Pt T, aeval z f = 0 ∧ C.good z) ∧
      (∃ z : Pt T, aeval z g = 0 ∧ D.good z) ∧
      (∀ z : Pt T, aeval z f = 0 → C.good z →
        aeval (C.act z) g = 0 ∧ D.good (C.act z) ∧ D.act (C.act z) = z) ∧
      (∀ z : Pt T, aeval z g = 0 → D.good z →
        aeval (D.act z) f = 0 ∧ C.good (D.act z) ∧ C.act (D.act z) = z) := by
  obtain ⟨c,hc,hxy⟩ := Chart.realize x y gh
  obtain ⟨d,hd,hyx⟩ := Chart.realize y x gh'
  obtain ⟨C,hC⟩ := c.shrink d
  obtain ⟨D,hD⟩ := d.shrink c
  have hx : c.both d x := ⟨hc,by rw [hxy]; exact hd⟩
  have hy : d.both c y := ⟨hd,by rw [hyx]; exact hc⟩
  refine ⟨C,D,point x f C hf ((hC x).1.mpr hx),point y g D hg ((hD y).1.mpr hy),?_,?_⟩
  · intro z hz h
    rw [(hC z).2 h]
    have k := (hC z).1.mp h
    obtain ⟨ha,hb⟩ := c.transport d f g x ker hx (by rwa [hxy]) (by rwa [hxy]) z hz k
    have hv := (hD (c.act z)).1.mpr ⟨k.2,by rw [hb]; exact k.1⟩
    exact ⟨ha,hv,((hD _).2 hv).trans hb⟩
  · intro z hz h
    rw [(hD z).2 h]
    have k := (hD z).1.mp h
    obtain ⟨ha,hb⟩ := d.transport c g f y ker' hy (by rwa [hyx]) (by rwa [hyx]) z hz k
    have hv := (hC (d.act z)).1.mpr ⟨k.2,by rw [hb]; exact k.1⟩
    exact ⟨ha,hv,((hC _).2 hv).trans hb⟩

end PT25

/- PointedChartEncode. Source of the problem and encodings:
Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely
Generated Subrings, classification.tex at
https://github.com/GFRIEND-Eunha-Yuju/hilbert-tenth-number-fields/blob/53bd725dcc2d7542041b494db76d216d131f391c/paper/sections/classification.tex
The sparse induction adapts our earlier local ontoH proof for field systems. Coefficient
surjectivity is proved directly by division by X using only Mathlib. -/

namespace PT25
open MvPolynomial
noncomputable section

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)
abbrev T := A × A × A × A × A

def pol (v : A) := (v.zipIdx.map (fun t =>
    Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum

variable {K : Type} [Field K] [NumberField K]

def val (a : K) (v : A) := Polynomial.aeval a (pol v)

def H (a : K) (p : P) :=
  let h : MvPolynomial (Fin 2) K := (p.map (fun t =>
    MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum
  h

def curve (a : K) (t : T) :=
  (⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩ : WeierstrassCurve K)

private lemma pol_cons (c : ℚ) (l : A) :
    pol (c::l) = Polynomial.C c + pol l * Polynomial.X := by
  simp only [pol,List.zipIdx_cons',List.map_cons,List.map_map,List.sum_cons,pow_zero,mul_one]
  congr 1
  generalize l.zipIdx = z
  induction z with
  | nil => simp
  | cons t z ih =>
    simp only [List.map_cons,List.sum_cons,ih,add_mul]
    congr 1
    change Polynomial.C t.1 * Polynomial.X ^ (t.2 + 1) = _
    rw [pow_succ,mul_assoc]

private lemma ontoPol (p : Polynomial ℚ) : ∃ l, pol l = p := by
  by_cases h : p = 0
  · exact ⟨[], by simp [pol,h]⟩
  obtain ⟨l,hl⟩ := ontoPol p.divX
  exact ⟨p.coeff 0 :: l, by rw [pol_cons,hl,add_comm,Polynomial.divX_mul_X_add]⟩
termination_by p.degree
decreasing_by exact Polynomial.degree_divX_lt h

private lemma valOnto (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (x : K) : ∃ v, val a v = x := by
  have h : x ∈ Algebra.adjoin ℚ ({a} : Set K) := by simp [ha]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,hp⟩ := h
  obtain ⟨l,rfl⟩ := ontoPol p
  exact ⟨l,hp⟩

lemma enc (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (p : MvPolynomial (Fin 2) K) : ∃ q : P, H a q = p := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨v,hv⟩ := valOnto a ha x
    exact ⟨[(v,0,0)],by simp [H,hv]⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u ++ v,by simp [H]⟩
  | mul_X p i hp =>
    obtain ⟨u,rfl⟩ := hp
    fin_cases i
    · change ∃ v, H a v = H a u * X 0
      refine ⟨u.map (fun t => (t.1,t.2.1+1,t.2.2)),?_⟩
      induction u with
      | nil => simp [H]
      | cons t u ih =>
        unfold H at *
        simp only [List.map_cons,List.sum_cons,add_mul,ih,pow_succ]
        ring
    · change ∃ v, H a v = H a u * X 1
      refine ⟨u.map (fun t => (t.1,t.2.1,t.2.2+1)),?_⟩
      induction u with
      | nil => simp [H]
      | cons t u ih =>
        unfold H at *
        simp only [List.map_cons,List.sum_cons,add_mul,ih,pow_succ]
        ring

lemma encCurve (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (E : WeierstrassCurve K) : ∃ t : T, curve a t = E := by
  obtain ⟨a₁,a₂,a₃,a₄,a₆⟩ := E
  obtain ⟨u₁,rfl⟩ := valOnto a ha a₁
  obtain ⟨u₂,rfl⟩ := valOnto a ha a₂
  obtain ⟨u₃,rfl⟩ := valOnto a ha a₃
  obtain ⟨u₄,rfl⟩ := valOnto a ha a₄
  obtain ⟨u₆,rfl⟩ := valOnto a ha a₆
  exact ⟨(u₁,u₂,u₃,u₄,u₆),rfl⟩

end
end PT25

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely
Generated Subrings, §4, GFRIEND-Eunha-Yuju/hilbert-tenth-number-fields @ 53bd725dcc.
PointedChartEncode. This coordinate construction uses Mathlib's definition of
WeierstrassCurve.Affine.CoordinateRing as an AdjoinRoot and its fraction field. -/

namespace PT25
open MvPolynomial
variable {K : Type} [Field K]

private noncomputable def plane (K : Type) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  ((renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv K 1)).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))

private lemma planeX : plane K (X 0) = Polynomial.C Polynomial.X := by
  simp only [plane, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_left]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ]
  simp

private lemma planeY : plane K (X 1) = Polynomial.X := by
  simp [plane, finSuccEquiv_X_zero]

private lemma planeC (a : K) : plane K (C a) = Polynomial.C (Polynomial.C a) :=
  (plane K).commutes a

private lemma gen {L : Type} [Field L] [Algebra K L] (y : Fin 2 → L)
    (r : MvPolynomial (Fin 2) K) :
    aeval y r ∈ IntermediateField.adjoin K (Set.range y) := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact IntermediateField.algebraMap_mem _ _
  | add p q hp hq =>
    rw [map_add]
    exact IntermediateField.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact IntermediateField.mul_mem _ hp (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))

theorem ecdata [NumberField K] (E : WeierstrassCurve K) (_hE : E.IsElliptic) :
    let F := E.toAffine.FunctionField
    ∃ (g : MvPolynomial (Fin 2) K) (y : Fin 2 → F),
      IntermediateField.adjoin K (Set.range y) = ⊤ ∧ aeval y g = 0 ∧
      (∀ r : MvPolynomial (Fin 2) K, aeval y r = 0 → g ∣ r) ∧
      ∀ z : Fin 2 → AlgebraicClosure K, aeval z g = 0 ↔
        (E.map (algebraMap K (AlgebraicClosure K))).toAffine.Equation (z 0) (z 1) := by
  intro F
  let R := E.toAffine.CoordinateRing
  let p := E.toAffine.polynomial
  let g : MvPolynomial (Fin 2) K := X 1 ^ 2 + (C E.a₁ * X 0 + C E.a₃) * X 1 -
    (X 0 ^ 3 + C E.a₂ * X 0 ^ 2 + C E.a₄ * X 0 + C E.a₆)
  have hg : plane K g = p := by
    dsimp only [g, p, WeierstrassCurve.Affine.polynomial]
    simp only [map_sub, map_add, map_mul, map_pow, planeX, planeY, planeC]
  let φ : MvPolynomial (Fin 2) K →ₐ[K] R :=
    ((AdjoinRoot.mkₐ p).restrictScalars K).comp (plane K).toAlgHom
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] F := (IsScalarTower.toAlgHom K R F).comp φ
  let y : Fin 2 → F := fun i => ψ (X i)
  have hy : aeval y = ψ := by
    ext i
    exact aeval_X y i
  have ev (r : MvPolynomial (Fin 2) K) :
      aeval y r = algebraMap R F (AdjoinRoot.mk p (plane K r)) := by
    rw [hy]
    rfl
  refine ⟨g, y, ?_, ?_, ?_, ?_⟩
  · have hm (a : R) : algebraMap R F a ∈ IntermediateField.adjoin K (Set.range y) := by
      obtain ⟨q,hq⟩ := AdjoinRoot.mk_surjective (g := p) a
      obtain ⟨r, rfl⟩ := (plane K).surjective q
      rw [← hq, ← ev]
      exact gen y r
    apply top_unique
    intro x _
    obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective R x
    rw [← h]
    exact IntermediateField.div_mem _ (hm a) (hm b)
  · rw [ev, hg, AdjoinRoot.mk_self, map_zero]
  · intro r hr
    rw [ev, ← map_zero (algebraMap R F)] at hr
    have hdiv := AdjoinRoot.mk_eq_zero.mp (IsFractionRing.injective R F hr)
    obtain ⟨q,hq⟩ := hdiv
    obtain ⟨s, rfl⟩ := (plane K).surjective q
    exact ⟨s, (plane K).injective (by rw [map_mul, hg, hq])⟩
  · intro z
    dsimp only [g]
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, add_mul, add_assoc]
    rfl

end PT25

namespace PT25
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] [NumberField K]

abbrev B := P × P × P

def vec {L : Type} (z : L × L) : Pt L := ![z.1,z.2]

lemma recover {L : Type} (z : Pt L) : vec (z 0,z 1) = z := by
  funext i
  fin_cases i <;> rfl

lemma vec_inj {L : Type} : Function.Injective (vec (L := L)) := by
  intro a b h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

def evP (a : K) (p : P) (z : AlgebraicClosure K × AlgebraicClosure K) :=
  eval (vec z) (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p))

lemma evP_eq (a : K) (p : P) (z : AlgebraicClosure K × AlgebraicClosure K) :
    evP a p z = aeval (vec z) (H a p) := by
  unfold evP
  rw [eval_map]
  rfl

def loc (a : K) (r : B) (z : AlgebraicClosure K × AlgebraicClosure K) :=
  evP a r.2.2 z ≠ 0

def actP (a : K) (r : B) (z : AlgebraicClosure K × AlgebraicClosure K) :=
  (evP a r.1 z / evP a r.2.2 z, evP a r.2.1 z / evP a r.2.2 z)

lemma encChart (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (C : Chart K) :
    ∃ r : B, ∀ z : AlgebraicClosure K × AlgebraicClosure K,
      (loc a r z ↔ C.good (vec z)) ∧ vec (actP a r z) = C.act (vec z) := by
  obtain ⟨u,hu⟩ := enc a ha (C.num 0)
  obtain ⟨v,hv⟩ := enc a ha (C.num 1)
  obtain ⟨w,hw⟩ := enc a ha C.den
  refine ⟨⟨u,v,w⟩,?_⟩
  intro z
  constructor
  · simp only [loc,evP_eq,hw,Chart.good]
  · simp only [actP,evP_eq,hu,hv,hw]
    exact recover (C.act (vec z))

omit [NumberField K] in
lemma identify {F : Type} [Field F] [Algebra K F] (x y : F) (f : M K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (hf : aeval ![x,y] f = 0)
    (ht : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y))
    (gh : IntermediateField.adjoin K ({x,y} : Set F) = ⊤) :
    IntermediateField.adjoin K (Set.range ![x,y]) = ⊤ ∧
      (∀ r : M K, aeval ![x,y] r = 0 → f ∣ r) := by
  have ran : Set.range ![x,y] = ({x,y} : Set F) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|h)
      · exact ⟨0,rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact ⟨1,rfl⟩
  refine ⟨by rwa [ran],PlaneG0.plane_kernel f ![x,y] (reflect_irred f hi) hf ?_⟩
  by_contra! h
  exact ht ⟨not_not.mp (h 0),not_not.mp (h 1)⟩

end
end PT25

open PT25
theorem Conjectures.CenterManuscripts.PointedChartEncode : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Bir := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (E : WeierstrassCurve K) => let F := E.toAffine.FunctionField; ∃ x y : F, MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) ∧ IntermediateField.adjoin K ({x,y} : Set F) = ⊤; let T := A × A × A × A × A; let B := P × P × P; let W := T × B × B; let curve := fun {K : Type} [Field K] [NumberField K] (a : K) (t : T) => (⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩ : WeierstrassCurve K); let ok := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (w : W) => let L := AlgebraicClosure K; let e := curve a w.1; let ev := fun (q : P) (z : L × L) => MvPolynomial.eval ![z.1,z.2] (MvPolynomial.map (algebraMap K L) (H a q)); let loc := fun (r : B) (z : L × L) => ev r.2.2 z ≠ 0; let act := fun (r : B) (z : L × L) => (ev r.1 z / ev r.2.2 z,ev r.2.1 z / ev r.2.2 z); let U := {z : L × L | ev p z = 0 ∧ loc w.2.1 z}; let V := {z : L × L | (e.map (algebraMap K L)).toAffine.Equation z.1 z.2 ∧ loc w.2.2 z}; e.IsElliptic ∧ U.Nonempty ∧ V.Nonempty ∧ (∀ z ∈ U, act w.2.1 z ∈ V ∧ act w.2.2 (act w.2.1 z) = z) ∧ (∀ z ∈ V, act w.2.2 z ∈ U ∧ act w.2.1 (act w.2.2 z) = z); ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ∀ E : WeierstrassCurve K, E.IsElliptic → Bir a p E → ∃ w : W, curve a w.1 = E ∧ ok a p w) := by
  classical
  intro A' P' pol' valid val' Z H' Abs Bir T' B' W' curve' ok K _ _ a l ha p hi E hE hb
  have hgen : Algebra.adjoin ℚ ({a} : Set K) = ⊤ := ha.2
  obtain ⟨e,rfl⟩ := encCurve a hgen E
  obtain ⟨x₀,x₁,hf,ht,hx⟩ := hb
  have idata := identify x₀ x₁ (H a p) hi hf ht hx
  obtain ⟨g,y,hy,hg,hker,heq⟩ := ecdata (curve a e) hE
  obtain ⟨C,D,⟨u,hu,hC⟩,⟨v,hv,hD⟩,hc,hd⟩ :=
    PT25.inverse (T := AlgebraicClosure K) ![x₀,x₁] y (H a p) g
      idata.1 hy hf hg idata.2 hker
  obtain ⟨r,hr⟩ := encChart a hgen C
  obtain ⟨s,hs⟩ := encChart a hgen D
  refine ⟨⟨e,r,s⟩,rfl,hE,?_,?_,?_,?_⟩
  · refine ⟨(u 0,u 1),?_,(hr _).1.mpr ?_⟩
    · change evP a p (u 0,u 1) = 0
      rw [evP_eq,recover,hu]
    · rwa [recover]
  · refine ⟨(v 0,v 1),(heq v).mp hv,(hs _).1.mpr ?_⟩
    rwa [recover]
  · intro z hz
    change evP a p z = 0 ∧ loc a r z at hz
    rw [evP_eq] at hz
    obtain ⟨h₁,h₂,h₃⟩ := hc (vec z) hz.1 ((hr z).1.mp hz.2)
    refine ⟨⟨(heq (vec (actP a r z))).mp ?_,(hs (actP a r z)).1.mpr ?_⟩,?_⟩
    · rwa [(hr z).2]
    · rwa [(hr z).2]
    · change actP a s (actP a r z) = z
      apply vec_inj
      rw [(hs _).2,(hr _).2,h₃]
  · intro z hz
    have hz' : MvPolynomial.aeval (vec z) g = 0 := (heq (vec z)).mpr hz.1
    obtain ⟨h₁,h₂,h₃⟩ := hd (vec z) hz' ((hs z).1.mp hz.2)
    refine ⟨⟨?_,(hr (actP a s z)).1.mpr ?_⟩,?_⟩
    · change evP a p (actP a s z) = 0
      rw [evP_eq,(hs z).2,h₁]
    · rwa [(hs z).2]
    · change actP a r (actP a s z) = z
      apply vec_inj
      rw [(hr _).2,(hs _).2,h₃]
