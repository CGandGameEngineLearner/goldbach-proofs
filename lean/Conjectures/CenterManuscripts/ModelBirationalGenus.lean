import Mathlib

/- Transfer a rational chart on closed points to every nonconstant point
over every field extension. A nonconstant point of an irreducible plane
curve has exactly the expected kernel by the dimension drop. Polynomial
identities on the chart can then be tested on its closed specializations. -/
namespace GenericCharts
open MvPolynomial
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K]
abbrev Plane (K : Type) [CommRing K] := MvPolynomial (Fin 2) K

lemma detected {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (x : A) (h : ∀ f : A →ₐ[K] K, f x = 0) : x = 0 := by
  obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K A)
  obtain ⟨p,rfl⟩ := hf x
  let I := RingHom.ker f.toRingHom
  have pr : I.IsPrime := RingHom.ker_isPrime _
  suffices hp : p ∈ I from RingHom.mem_ker.mp hp
  rw [← pr.radical,← vanishingIdeal_zeroLocus_eq_radical (K := K),mem_vanishingIdeal_iff]
  intro u hu
  have le : RingHom.ker f.toRingHom ≤ RingHom.ker (aeval u : MvPolynomial s K →ₐ[K] K).toRingHom :=
    fun q hq => RingHom.mem_ker.mpr (mem_zeroLocus_iff.mp hu q hq)
  have hz := h (AlgHom.liftOfSurjective f hf (aeval u) le)
  rwa [AlgHom.liftOfSurjective_apply] at hz

omit [IsAlgClosed K] in
lemma max_over_plane {p : Plane K} (hi : Irreducible p) {J : Ideal (Plane K)}
    [J.IsPrime] (h : Ideal.span {p} < J) : J.IsMaximal := by
  let I : Ideal (Plane K) := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let π := Ideal.Quotient.mk I
  have sur : Function.Surjective π := Ideal.Quotient.mk_surjective
  have dim : ringKrullDim (Plane K ⧸ I) ≤ 1 := by
    have hh := ringKrullDim_succ_le_of_surjective π sur
      (mem_nonZeroDivisors_of_ne_zero hi.ne_zero)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p)))
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    simpa [Plane,show (2 : WithBot ℕ∞) = 1 + 1 by norm_num] using hh
  have small : Ring.KrullDimLE 1 (Plane K ⧸ I) := Ring.krullDimLE_iff.mpr (by simpa using dim)
  have ker : RingHom.ker π = I := Ideal.mk_ker
  have hle : RingHom.ker π ≤ J := ker.trans_le h.le
  have eq : Ideal.comap π (Ideal.map π J) = J :=
    (Ideal.comap_map_of_surjective' _ sur _).trans (sup_eq_left.mpr hle)
  have e : Ideal.map π J ≠ ⊥ := by
    intro z
    rw [z] at eq
    exact h.ne (ker.symm.trans eq)
  have : (Ideal.map π J).IsMaximal := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
    small _ e (Ideal.map_isPrime_of_surjective sur hle)
  exact eq ▸ Ideal.comap_isMaximal_of_surjective π sur (K := Ideal.map π J)

def Moving (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] (v : L × L) :=
  ¬ (IsAlgebraic K v.1 ∧ IsAlgebraic K v.2)

lemma generic {p : Plane K} (hi : Irreducible p) (x y : L)
    (e : aeval ![x,y] p = 0) (hm : Moving K (x,y)) :
    RingHom.ker (aeval ![x,y] : Plane K →ₐ[K] L) = Ideal.span {p} := by
  let I := RingHom.ker (aeval ![x,y] : Plane K →ₐ[K] L)
  have : I.IsPrime := RingHom.ker_isPrime _
  have le : Ideal.span {p} ≤ I := Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr e))
  rcases le.eq_or_lt with eq | lt
  · exact eq.symm
  obtain ⟨z,hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal K (max_over_plane hi lt)
  have aux (i : Fin 2) : IsAlgebraic K (![x,y] i) := by
    have mem : X i - C (z i) ∈ I := by
      rw [hz,mem_vanishingIdeal_singleton_iff]
      simp
    have val : aeval ![x,y] (X i - C (z i)) = 0 := RingHom.mem_ker.mp mem
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at val
    rw [val]
    exact isAlgebraic_algebraMap _
  exact (hm ⟨aux 0,aux 1⟩).elim


abbrev Chart := Plane ℤ × Plane ℤ × Plane ℤ

def val {R : Type} [CommRing R] (p : Plane ℤ) (x y : R) := aeval ![x,y] p
lemma agrees {R : Type} [CommRing R] [Algebra ℤ R] (p : Plane ℤ) (x y : R) :
    aeval ![x,y] p = val p x y := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [val]
  | add p q a b => simp only [val,map_add] at *; rw [a,b]
  | mul_X p i h => simp only [val,map_mul,aeval_X] at *; rw [h]

def act {R : Type} [Field R] (p : Chart) (u : R × R) : R × R :=
  (val p.2.1 u.1 u.2 / val p.1 u.1 u.2,val p.2.2 u.1 u.2 / val p.1 u.1 u.2)

lemma move {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Plane ℤ) (x y : R) : f (val p x y) = val p (f x) (f y) := by
  have e : f.toIntAlgHom.comp (aeval ![x,y] : Plane ℤ →ₐ[ℤ] R) =
      (aeval ![f x,f y] : Plane ℤ →ₐ[ℤ] S) := by
    ext i
    fin_cases i <;> simp
  exact DFunLike.congr_fun e p

omit [IsAlgClosed K] in
lemma scalar (p : Plane ℤ) (x y : L) :
    aeval ![x,y] (MvPolynomial.map (Int.castRingHom K) p) = val p x y := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [val]
  | add p q a b => simp only [val,map_add] at *; rw [a,b]
  | mul_X p i h => simp only [val,map_mul,map_X,aeval_X] at *; rw [h]

omit [IsAlgClosed K] in
lemma algebraic {x y : L} (hx : IsAlgebraic K x) (hy : IsAlgebraic K y)
    (p : Plane ℤ) : IsAlgebraic K (val p x y) := by
  rw [← scalar (K := K)]
  generalize MvPolynomial.map (Int.castRingHom K) p = P
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact isAlgebraic_algebraMap _
  | add p q a b => rw [map_add]; exact a.add b
  | mul_X p i h =>
    rw [map_mul,aeval_X]
    exact h.mul (by fin_cases i; exact hx; exact hy)

omit [IsAlgClosed K] in
lemma pull {q : Chart} (x y : L) (h : Moving K (act q (x,y))) : Moving K (x,y) := by
  rintro ⟨hx,hy⟩
  have aux (p : Plane ℤ) : IsAlgebraic K (val p x y / val q.1 x y) := by
    rw [div_eq_mul_inv]
    exact (algebraic hx hy p).mul (algebraic hx hy q.1).inv
  exact h ⟨aux _,aux _⟩


def Valid {R : Type} [Field R] (l : Plane ℤ) (p : Chart) (u : R × R) :=
  val l u.1 u.2 = 0 ∧ val p.1 u.1 u.2 ≠ 0

def Law (K : Type) [Field K] (l w : Plane ℤ) (p q : Chart) :=
  ∀ z : K × K, Valid l p z → Valid w q (act p z) ∧ act q (act p z) = z

section Relations
variable {A B : Type} [CommRing A] [CommRing B] {l : Plane ℤ} {p : Chart}

def Link (l : Plane ℤ) (p : Chart) (x y u v r : A) : Prop :=
  val l x y = 0 ∧ val p.1 x y * r = 1 ∧
  val p.2.1 x y = u * val p.1 x y ∧ val p.2.2 x y = v * val p.1 x y

lemma link_map (f : A →+* B) {x y u v r : A} (hf : Function.Injective f) :
    Link l p (f x) (f y) (f u) (f v) (f r) ↔ Link l p x y u v r := by
  unfold Link
  simp only [← move f,← map_mul,← map_one f,← map_zero f,hf.eq_iff]

omit [IsAlgClosed K] in
lemma readLink (f : A →+* K) {x y u v r : A} (h : Link l p x y u v r) :
    Valid l p (f x,f y) ∧ act p (f x,f y) = (f u,f v) := by
  obtain ⟨hl,hr,hu,hv⟩ := h
  have d : f (val p.1 x y) ≠ 0 := by
    have e := congrArg f hr
    rw [map_mul,map_one] at e
    exact left_ne_zero_of_mul (e.trans_ne one_ne_zero)
  simp only [Valid,act,← move f,hl,map_zero,hu,hv,map_mul,d,
    mul_div_cancel_right₀ _ d,ne_eq,not_false_eq_true,and_self]

omit [Algebra K L] in
lemma transport [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    {w : Plane ℤ} {q : Chart} (law : Law K l w p q)
    {x y u v r : A} (h : Link l p x y u v r) (g : A →+* L) (hg : Function.Injective g) :
    val w (g u) (g v) = 0 ∧ act q (g u,g v) = (g x,g y) := by
  have step (f : A →ₐ[K] K) :
      Valid w q (f u,f v) ∧ act q (f u,f v) = (f x,f y) := by
    obtain ⟨e,d⟩ := readLink f.toRingHom h
    have i := law _ e
    rw [d] at i
    exact i
  have e : val w u v = 0 := detected (K := K) _ fun f =>
    (move f.toRingHom _ _ _).trans (step f).1.1
  have d : val q.1 u v ≠ 0 := by
    intro h0
    apply one_ne_zero (detected (K := K) (1 : A) _)
    intro f
    exact ((step f).1.2 ((move f.toRingHom _ _ _).symm.trans
      ((congrArg f h0).trans (map_zero _)))).elim
  have coord (a : A) (b : Plane ℤ)
      (test : ∀ f : A →ₐ[K] K, val b (f u) (f v) / val q.1 (f u) (f v) = f a) :
      val b (g u) (g v) / val q.1 (g u) (g v) = g a := by
    have t : val b u v - a * val q.1 u v = 0 := by
      apply detected (K := K)
      intro f
      change f.toRingHom _ = _
      rw [map_sub,map_mul,move,move,sub_eq_zero]
      exact (div_eq_iff (step f).1.2).mp (test f)
    rw [← move,← move,(sub_eq_zero.mp t),map_mul,mul_div_cancel_right₀]
    exact fun z => d (hg (z.trans (map_zero _).symm))
  refine ⟨(move g _ _ _).symm.trans ((congrArg g e).trans (map_zero _)),Prod.ext ?_ ?_⟩
  · exact coord x q.2.1 fun f => congrArg Prod.fst (step f).2
  · exact coord y q.2.2 fun f => congrArg Prod.snd (step f).2

end Relations


def Param (K L : Type) [Field K] [Field L] [Algebra K L] (l : Plane ℤ) :=
  ∃ x y : L, val l x y = 0 ∧ Moving K (x,y)

theorem transfer {l w : Plane ℤ} {p q : Chart}
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom K) l))
    (hn : ∃ z : K × K, Valid l p z) (law : Law K l w p q)
    (param : Param K L l) : Param K L w := by
  obtain ⟨x,y,e,m⟩ := param
  have d : val p.1 x y ≠ 0 := by
    intro hd
    have h := generic hi x y ((scalar _ _ _).trans e) m
    let j := MvPolynomial.map (σ := Fin 2) (Int.castRingHom K)
    have a : j p.1 ∈ RingHom.ker (aeval ![x,y] : Plane K →ₐ[K] L) :=
      RingHom.mem_ker.mpr ((scalar _ _ _).trans hd)
    rw [h] at a
    obtain ⟨z,b,c⟩ := hn
    have incl : Ideal.span {j l} ≤ RingHom.ker (aeval ![z.1,z.2] : Plane K →ₐ[K] K) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr ((scalar _ _ _).trans b)))
    exact c ((scalar (K := K) _ _ _).symm.trans (RingHom.mem_ker.mp (incl a)))
  let u := (act p (x,y)).1
  let v := (act p (x,y)).2
  let r := (val p.1 x y)⁻¹
  have h : Link l p x y u v r :=
    ⟨e,mul_inv_cancel₀ d,(div_mul_cancel₀ _ d).symm,(div_mul_cancel₀ _ d).symm⟩
  let t : Set L := {x,y,u,v,r}
  let A := Algebra.adjoin K t
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (by simp [t])
  have mem {a : L} (ha : a ∈ t) : a ∈ A := Algebra.subset_adjoin ha
  let g := A.val.toRingHom
  have hg : Function.Injective g := Subtype.val_injective
  have rel : Link l p (⟨x,mem (by simp [t])⟩ : A) ⟨y,mem (by simp [t])⟩
      ⟨u,mem (by simp [t])⟩ ⟨v,mem (by simp [t])⟩ ⟨r,mem (by simp [t])⟩ :=
    (link_map g hg).mp h
  obtain ⟨hw,back⟩ := transport law rel g hg
  refine ⟨u,v,hw,pull (q := q) _ _ ?_⟩
  change act q (u,v) = (x,y) at back
  rwa [back]

end
end GenericCharts

open GenericCharts
theorem Conjectures.CenterManuscripts.ModelBirationalGenus : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); ∀ l w p q, absq l → absq w → iso l w p q → (one l ↔ one w)) := by
  classical
  intro poly Z absq high K par one bad M ev U app iso l w p q hl hw eqv
  obtain ⟨pl,pw,fwd,bwd⟩ := eqv
  let shape (p : M) : Chart := (poly p.1,poly p.2.1,poly p.2.2)
  have eq (L : Type) [Field L] [Algebra K L] :
      Param K L (poly l) ↔ Param K L (poly w) :=
    ⟨transfer (p := shape p) (q := shape q) hl pl fwd,
     transfer (p := shape q) (q := shape p) hw pw bwd⟩
  have hh : high l ↔ high w := by
    constructor
    · rintro ⟨_,h⟩
      refine ⟨hw,?_⟩
      intro E he x y e
      by_contra m
      obtain ⟨u,v,d,a⟩ := (eq E.toAffine.FunctionField).mpr ⟨x,y,(agrees _ _ _).symm.trans e,m⟩
      exact a (h E u v ((agrees _ _ _).trans d))
    · rintro ⟨_,h⟩
      refine ⟨hl,?_⟩
      intro E he x y e
      by_contra m
      obtain ⟨u,v,d,a⟩ := (eq E.toAffine.FunctionField).mp ⟨x,y,(agrees _ _ _).symm.trans e,m⟩
      exact a (h E u v ((agrees _ _ _).trans d))
  have hp : par l ↔ par w := by
    unfold par
    simp only [agrees]
    exact eq (RatFunc K)
  exact and_congr (iff_of_true hl hw) (and_congr (not_congr hh) (not_congr hp))
