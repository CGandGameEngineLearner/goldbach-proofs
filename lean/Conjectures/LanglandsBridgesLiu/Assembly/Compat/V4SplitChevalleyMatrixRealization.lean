-- Adapted from community proof Conjectures.LanglandsBridges.V4SplitChevalleyMatrixRealization.
-- Source revision d0c6131b52d870a2f0a635b560b87052ed12d9b2, original SHA256 ab2d65458d3ec5d422c84917c58a6a24288265a3a5ec8ce92b2f9b0a8fa02bc0.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridges.V4SplitModelScalarExtension
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4IntegralCurvesRootRealization
noncomputable section
namespace IntegralSplit
open MvPolynomial
variable {B σ : Type} [Field B]

theorem perfect (B : Type) [Field B] : PerfectField (⊥ : Subfield B) := by
  rcases CharP.char_is_prime_or_zero B (ringChar B) with h|h
  · letI : Fact (ringChar B).Prime := ⟨h⟩
    letI := ZMod.algebra B (ringChar B)
    exact PerfectField.of_ringEquiv (Subfield.botEquivZMod B (ringChar B)).symm
  · haveI : CharP B 0 := h ▸ (inferInstance : CharP B (ringChar B))
    letI := CharP.charP_to_charZero B
    exact PerfectField.of_ringEquiv (Subfield.botEquivRat B).symm

theorem prime_fixed [IsAlgClosed B] (alg : ∀ x : B, IsIntegral (⊥ : Subfield B) x)
    {x : B} (fix : ∀ e : B ≃ₐ[(⊥ : Subfield B)] B, e x = x) : x ∈ (⊥ : Subfield B) := by
  letI : Algebra.IsAlgebraic (⊥ : Subfield B) B := ⟨fun x => (alg x).isAlgebraic⟩
  letI := perfect B
  haveI : IsAlgClosure (⊥ : Subfield B) B := ⟨inferInstance,inferInstance⟩
  haveI : IsGalois (⊥ : Subfield B) B := IsGalois.mk
  obtain ⟨y,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (⊥ : Subfield B)) x).mpr fix
  exact y.property

theorem clearOne {x : B} (h : x ∈ (⊥ : Subfield B)) :
    ∃ a b : ℤ, (b : B) ≠ 0 ∧ (b : B) * x = (a : B) := by
  rw [← Subfield.closure_empty] at h
  induction h using Subfield.closure_induction with
  | mem y h => exact h.elim
  | one => exact ⟨1,1,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,hb,ex⟩ := hx
    obtain ⟨c,d,hd,ey⟩ := hy
    refine ⟨d*a+b*c,b*d,by push_cast; exact mul_ne_zero hb hd,?_⟩
    push_cast
    rw [← ex,← ey]
    ring
  | neg x _ hx =>
    obtain ⟨a,b,hb,ex⟩ := hx
    exact ⟨-a,b,hb,by simp [ex]⟩
  | inv x _ hx =>
    by_cases h0 : x = 0
    · exact ⟨0,1,by simp [h0]⟩
    obtain ⟨a,b,hb,ex⟩ := hx
    exact ⟨b,a,by rw [← ex];exact mul_ne_zero hb h0,by rw [← ex,mul_inv_cancel_right₀ h0]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,hb,ex⟩ := hx
    obtain ⟨c,d,hd,ey⟩ := hy
    exact ⟨a*c,b*d,by push_cast; exact mul_ne_zero hb hd,by push_cast; rw [← ex,← ey];ring⟩

theorem clearPoly (f : MvPolynomial σ B) (h : ∀ i, f.coeff i ∈ (⊥ : Subfield B)) :
    ∃ (a : B) (p : MvPolynomial σ ℤ), a ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom B) p = C a * f := by
  classical
  suffices aux : ∀ s : Finset (σ →₀ ℕ), ∃ (a : ℤ) (p : MvPolynomial σ ℤ), (a : B) ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom B) p =
        C (a:B) * (∑ i ∈ s, monomial i (f.coeff i)) by
    obtain ⟨a,p,ha,hp⟩ := aux f.support
    rw [← f.as_sum] at hp
    exact ⟨a,p,ha,hp⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by simp⟩
  | @insert i s his ih =>
    obtain ⟨a,p,ha,hp⟩ := ih
    obtain ⟨b,c,hc,eq⟩ := clearOne (h i)
    refine ⟨a*c,C a * monomial i b + C c * p,by push_cast;exact mul_ne_zero ha hc,?_⟩
    rw [Finset.sum_insert his,map_add,map_mul,map_mul,hp,map_C,map_C,map_monomial]
    simp only [Int.coe_castRingHom,Int.cast_mul,map_mul,mul_add]
    rw [← eq, ← C_mul_monomial]
    ring

end IntegralSplit
end

noncomputable section
namespace IntegralSplit
open MvPolynomial
variable {B σ : Type} [Field B]

def Vanish (T : Set (σ → B)) (f : MvPolynomial σ B) := ∀ x ∈ T, eval x f = 0

theorem subtractBelow {f g : MvPolynomial σ B} (sub : g.support ⊆ f.support)
    {i : σ →₀ ℕ} (hi : i ∈ f.support) (gi : g.coeff i ≠ 0) :
    (f - C (f.coeff i / g.coeff i) * g).support ⊂ f.support := by
  constructor
  · intro j hj
    by_contra h
    have hjf : f.coeff j = 0 := not_ne_iff.mp (mt mem_support_iff.mpr h)
    have hjg : g.coeff j = 0 := not_ne_iff.mp (mt mem_support_iff.mpr (mt (@sub j) h))
    apply mem_support_iff.mp hj
    simp [coeff_C_mul,hjf,hjg]
  · intro rev
    apply mem_support_iff.mp (rev hi)
    simp [coeff_C_mul,div_mul_cancel₀ _ gi]

theorem minimal {T : Set (σ → B)} {x : σ → B}
    (ex : ∃ f, Vanish T f ∧ eval x f ≠ 0) :
    ∃ f, Vanish T f ∧ eval x f ≠ 0 ∧
      ∀ g, Vanish T g → g.support ⊂ f.support → g = 0 := by
  classical
  have hx : ∃ n, ∃ f, Vanish T f ∧ eval x f ≠ 0 ∧ f.support.card = n := by
    obtain ⟨f,hf,h⟩ := ex
    exact ⟨_,f,hf,h,rfl⟩
  obtain ⟨f,hf,fx,eq⟩ := Nat.find_spec hx
  have lower : ∀ g, Vanish T g → g.support ⊂ f.support → eval x g = 0 := by
    intro g hg sub
    by_contra h
    exact (Nat.not_lt.mpr ((le_of_eq eq).trans (Nat.find_min' hx ⟨g,hg,h,rfl⟩)))
      (Finset.card_lt_card sub)
  refine ⟨f,hf,fx,?_⟩
  intro g hg sub
  by_contra gn
  obtain ⟨i,hi⟩ := support_nonempty.mpr gn
  have h := subtractBelow sub.1 (sub.1 hi) (mem_support_iff.mp hi)
  have van : Vanish T (f - C (f.coeff i / g.coeff i) * g) := by
    intro y hy
    simp [hf y hy,hg y hy]
  have e := lower _ van h
  simp [lower g hg sub,fx] at e

theorem separate [IsAlgClosed B] (alg : ∀ x : B, IsIntegral (⊥ : Subfield B) x)
    {T : Set (σ → B)} (inv : ∀ e : B ≃ₐ[(⊥ : Subfield B)] B, ∀ z ∈ T, (fun i => e (z i)) ∈ T)
    {x : σ → B} (ex : ∃ f, Vanish T f ∧ eval x f ≠ 0) :
    ∃ p : MvPolynomial σ ℤ, (∀ z ∈ T, eval₂ (Int.castRingHom B) z p = 0) ∧
      eval₂ (Int.castRingHom B) x p ≠ 0 := by
  classical
  obtain ⟨f,hf,fx,minimality⟩ := minimal ex
  have nf : f ≠ 0 := fun e => fx (by rw [e,map_zero])
  obtain ⟨i,hi⟩ := support_nonempty.mpr nf
  have fi : f.coeff i ≠ 0 := mem_support_iff.mp hi
  let g := C (f.coeff i)⁻¹ * f
  have sub : g.support ⊆ f.support := by
    intro j hj
    apply mem_support_iff.mpr
    intro e
    exact mem_support_iff.mp hj (by simp [g,coeff_C_mul,e])
  have gi : g.coeff i = 1 := by simp [g,coeff_C_mul,fi]
  have gv : Vanish T g := fun y hy => by simp [g,hf y hy]
  have fixed : ∀ j, g.coeff j ∈ (⊥ : Subfield B) := by
    intro j
    apply prime_fixed alg
    intro e
    let φ := e.toRingEquiv.toRingHom
    let m := MvPolynomial.map φ g
    have mv : Vanish T m := by
      intro z hz
      have e1 : (φ ∘ (fun i => e.symm (z i))) = z := by ext i; exact e.apply_symm_apply _
      have a := congrArg φ (gv _ (inv e.symm z hz))
      rw [eval₂_comp,e1,map_zero] at a
      exact (eval_map φ z g).trans a
    have ms : m.support ⊆ f.support := (support_map_subset φ g).trans sub
    have mi : m.coeff i = 1 := by rw [show m = _ from rfl,coeff_map,gi,map_one]
    have low : (m - g).support ⊂ f.support := by
      refine ⟨(support_sub σ m g).trans (Finset.union_subset ms sub),?_⟩
      intro h
      exact mem_support_iff.mp (h hi) (by rw [coeff_sub,mi,gi,sub_self])
    have eq := sub_eq_zero.mp (minimality _ (fun y hy => by rw [map_sub,mv y hy,gv y hy,sub_self]) low)
    change φ (g.coeff j) = g.coeff j
    rw [← coeff_map]
    exact congrArg (fun p : MvPolynomial σ B => p.coeff j) eq
  obtain ⟨a,p,ha,hp⟩ := clearPoly g fixed
  refine ⟨p,?_,?_⟩
  · intro z hz
    rw [eval₂_eq_eval_map,hp,map_mul,gv z hz,mul_zero]
  · rw [eval₂_eq_eval_map,hp,map_mul,eval_C]
    exact mul_ne_zero ha (by simpa [g] using mul_ne_zero (inv_ne_zero fi) fx)
end IntegralSplit
end

noncomputable section
namespace IntegralSplit
open MvPolynomial
variable {B σ : Type} [Field B]

abbrev Mt (B : Type) (n : ℕ) := Matrix (Fin n) (Fin n) B
abbrev Zt (n : ℕ) := Bool × Fin n × Fin n
variable {n : ℕ}
def coord (x : (Mt B n)ˣ) (i : Zt n) :=
  if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
def generate (S : Set (Bˣ → (Mt B n)ˣ)) :=
  Submonoid.closure {x : (Mt B n)ˣ | ∃ a ∈ S, x ∈ Set.range a ∨ x⁻¹ ∈ Set.range a}
def locus (S : Set (Bˣ → (Mt B n)ˣ)) : Set (Zt n → B) :=
  coord '' (generate S : Set (Mt B n)ˣ)
def integral (S : Set (Bˣ → (Mt B n)ˣ)) :=
  ∀ a ∈ S, a 1 = 1 ∧ ∀ i : Zt n, ∃ (d : ℕ) (f : Polynomial ℤ), ∀ t : Bˣ,
    t.val ^ d * coord (a t) i = f.eval₂ (Int.castRingHom B) t.val

theorem invariant {S : Set (Bˣ → (Mt B n)ˣ)} (hs : integral S)
    (e : B ≃ₐ[(⊥ : Subfield B)] B) :
    ∀ z ∈ locus S, (fun i => e (z i)) ∈ locus S := by
  let φ := e.toRingEquiv.toRingHom
  let φM : Mt B n →+* Mt B n := φ.mapMatrix
  let ψ := Units.map φM.toMonoidHom
  have line (a) (ha : a ∈ S) (t : Bˣ) :
      ψ (a t) = a (Units.map φ.toMonoidHom t) := by
    let t' := Units.map φ.toMonoidHom t
    apply Units.ext
    ext i j
    obtain ⟨d,f,hf⟩ := (hs a ha).2 (true,i,j)
    have h := congrArg φ (hf t)
    rw [map_mul,map_pow,Polynomial.hom_eval₂,
      show φ.comp (Int.castRingHom B) = Int.castRingHom B from Subsingleton.elim _ _] at h
    change t'.val ^ d * φ ((a t).val i j) = f.eval₂ (Int.castRingHom B) t'.val at h
    have h' := hf t'
    change t'.val ^ d * (a t').val i j = _ at h'
    exact mul_left_cancel₀ (pow_ne_zero d t'.ne_zero) (h.trans h'.symm)
  have act (x : (Mt B n)ˣ) (hx : x ∈ generate S) : ψ x ∈ generate S := by
    induction hx using Submonoid.closure_induction with
    | mem x h =>
      obtain ⟨a,ha,hx⟩ := h
      apply Submonoid.subset_closure
      refine ⟨a,ha,?_⟩
      rcases hx with ⟨t,rfl⟩|⟨t,ht⟩
      · exact Or.inl ⟨_,(line a ha t).symm⟩
      · exact Or.inr ⟨_,by rw [← map_inv,← ht,line a ha]⟩
    | one => rw [map_one];exact (generate S).one_mem
    | mul x y _ _ hx hy => rw [map_mul];exact (generate S).mul_mem hx hy
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨ψ x,act x hx,?_⟩
  funext i
  unfold coord
  split <;> rfl

theorem finiteCut [Finite σ] [IsAlgClosed B] (alg : ∀ x : B, IsIntegral (⊥ : Subfield B) x)
    (T : Set (σ → B)) (inv : ∀ e : B ≃ₐ[(⊥ : Subfield B)] B, ∀ z ∈ T, (fun i => e (z i)) ∈ T) :
    ∃ S : Finset (MvPolynomial σ ℤ), ∀ x : σ → B,
      (∀ f, Vanish T f → eval x f = 0) ↔
        ∀ p ∈ S, eval₂ (Int.castRingHom B) x p = 0 := by
  classical
  let ψ := fun x : σ → B => eval₂Hom (Int.castRingHom B) x
  let I : Ideal (MvPolynomial σ ℤ) := ⨅ z : T, RingHom.ker (ψ z.val)
  obtain ⟨S,hs⟩ := I.fg_of_isNoetherianRing
  change Ideal.span (↑S : Set (MvPolynomial σ ℤ)) = I at hs
  have mem {p} : p ∈ I ↔ ∀ z ∈ T, eval₂ (Int.castRingHom B) z p = 0 := by
    rw [show I = _ from rfl, Ideal.mem_iInf]
    exact ⟨fun h z hz => (RingHom.mem_ker.mp (h ⟨z,hz⟩)),
      fun h z => RingHom.mem_ker.mpr (h z.val z.property)⟩
  refine ⟨S,?_⟩
  intro x
  constructor
  · intro h p hp
    have pi : p ∈ I := hs ▸ (Ideal.subset_span (show p ∈ (↑S : Set _) from hp))
    rw [eval₂_eq_eval_map]
    exact h _ fun z hz => (eval₂_eq_eval_map _ _ _).symm.trans (mem.mp pi z hz)
  · intro h f hf
    by_contra ne
    obtain ⟨p,van,nonzero⟩ := separate alg inv (x := x) ⟨f,hf,ne⟩
    have le : I ≤ RingHom.ker (ψ x) := by
      rw [← hs]
      exact Ideal.span_le.mpr (fun q hq => RingHom.mem_ker.mpr (h q hq))
    exact nonzero (RingHom.mem_ker.mp (le (mem.mpr van)))
end IntegralSplit
end

noncomputable section
namespace IntegralSplit
open MvPolynomial
variable {B σ : Type} [Field B]

def Regular (f : Bˣ → B) := ∃ (d : ℕ) (p : Polynomial B), ∀ t : Bˣ,
  t.val ^ d * f t = p.eval t.val

lemma rc (a : B) : Regular (fun _ : Bˣ => a) :=
  ⟨0,Polynomial.C a,fun t => by simp⟩

lemma Regular.mul {f g : Bˣ → B} (a : Regular f) (b : Regular g) :
    Regular (fun t => f t * g t) := by
  obtain ⟨d,p,h⟩ := a
  obtain ⟨e,q,k⟩ := b
  exact ⟨d+e,p*q,fun t => by rw [pow_add,Polynomial.eval_mul,← h,← k];ring⟩

lemma Regular.add {f g : Bˣ → B} (a : Regular f) (b : Regular g) :
    Regular (fun t => f t + g t) := by
  obtain ⟨d,p,h⟩ := a
  obtain ⟨e,q,k⟩ := b
  exact ⟨d+e,Polynomial.X^e*p+Polynomial.X^d*q,fun t => by
    rw [pow_add,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
        Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X,← h,← k];ring⟩

lemma regSum {ι : Type} (s : Finset ι) (f : ι → Bˣ → B) (h : ∀ i, Regular (f i)) :
    Regular (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rc (0:B)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Regular.extend [Infinite B] {f g : Bˣ → B} (a : Regular f) (b : Regular g)
    (h : ∀ t, f t ≠ 0 → g t = 0) (h1 : f 1 ≠ 0) : ∀ t, g t = 0 := by
  obtain ⟨d,p,hp⟩ := a
  obtain ⟨e,q,hq⟩ := b
  have prod : p*q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.diff (Set.finite_singleton (0:B))).mono
    intro x hx
    have nx : x ≠ 0 := hx.2
    let t := Units.mk0 x nx
    change (p*q).eval t.val = 0
    rw [Polynomial.eval_mul,← hp,← hq]
    by_cases z : f t = 0
    · simp [z]
    · simp [h t z]
  have q0 := (mul_eq_zero.mp prod).resolve_left (by
    intro e
    have r := hp 1
    simp [e,h1] at r)
  intro t
  have r := hq t
  rw [q0, Polynomial.eval_zero] at r
  exact (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ t.ne_zero)

variable {n : ℕ}
def smooth (a : Bˣ → (Mt B n)ˣ) :=
  ∀ i j, Regular (fun t => (a t).val i j) ∧ Regular (fun t => (a t).inv i j)

lemma smooth_const (x : (Mt B n)ˣ) : smooth (fun _ => x) :=
  fun i j => ⟨rc _,rc _⟩

lemma smooth.mul {a b : Bˣ → (Mt B n)ˣ} (u : smooth a) (v : smooth b) :
    smooth (fun t => a t * b t) := by
  intro i j
  constructor
  · simp only [Units.val_mul, Matrix.mul_apply]
    exact regSum Finset.univ (fun k t => (a t).val i k * (b t).val k j)
      fun k => (u i k).1.mul (v k j).1
  · change Regular (fun t => ((b t).inv * (a t).inv) i j)
    simp only [Matrix.mul_apply]
    exact regSum Finset.univ (fun k t => (b t).inv i k * (a t).inv k j)
      fun k => (v i k).2.mul (u k j).2

lemma smooth.ev {a : Bˣ → (Mt B n)ˣ} (u : smooth a) (f : MvPolynomial (Zt n) B) :
    Regular (fun t => eval (coord (a t)) f) := by
  induction f using MvPolynomial.induction_on with
  | C x => simp only [eval_C];exact rc x
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,eval_X]
    apply hf.mul
    rcases i with ⟨_|_,i,j⟩
    · exact (u i j).2
    · exact (u i j).1

lemma line_smooth {S : Set (Bˣ → (Mt B n)ˣ)} (hs : integral S)
    {a} (ha : a ∈ S) : smooth a := by
  have good (i : Zt n) : Regular (fun t => coord (a t) i) := by
    obtain ⟨d,f,hf⟩ := (hs a ha).2 i
    exact ⟨d,f.map (Int.castRingHom B),fun t => by rw [Polynomial.eval_map,hf]⟩
  exact fun i j => ⟨good (true,i,j),good (false,i,j)⟩
end IntegralSplit
end

noncomputable section
namespace IntegralSplit
open MvPolynomial
variable {B σ : Type} [Field B]

variable {n : ℕ} {S : Set (Bˣ → (Mt B n)ˣ)}
lemma inverseWord (x : (Mt B n)ˣ) (hx : x ∈ generate S) : x⁻¹ ∈ generate S := by
  induction hx using Submonoid.closure_induction with
  | mem x h =>
    obtain ⟨a,ha,h|h⟩ := h
    · exact Submonoid.subset_closure ⟨a,ha,Or.inr (by rwa [inv_inv])⟩
    exact Submonoid.subset_closure ⟨a,ha,Or.inl h⟩
  | one => rw [inv_one];exact (generate S).one_mem
  | mul x y _ _ hx hy => rw [mul_inv_rev];exact (generate S).mul_mem hy hx

lemma dense [Infinite B] (hs : integral S) (f g : MvPolynomial (Zt n) B)
    (h : ∀ x ∈ generate S, eval (coord x) (f*g) = 0)
    (y : (Mt B n)ˣ) (hy : y ∈ generate S) :
    ∀ x ∈ generate S, eval (coord x) f ≠ 0 → eval (coord (x * y)) g = 0 := by
  induction hy using Submonoid.closure_induction_left with
  | one =>
    intro x hx ne
    rw [mul_one]
    exact (mul_eq_zero.mp ((map_mul (eval (coord x)) f g).symm.trans (h x hx))).resolve_left ne
  | mul_left m hm y _ ih =>
    intro x hx ne
    have path : ∃ a : Bˣ → (Mt B n)ˣ, smooth a ∧ a 1 = 1 ∧
        (∀ t, a t ∈ generate S) ∧ m ∈ Set.range a := by
      obtain ⟨a,ha,hm|hm⟩ := hm
      · exact ⟨a,line_smooth hs ha,(hs a ha).1,
          fun t => Submonoid.subset_closure ⟨a,ha,Or.inl ⟨t,rfl⟩⟩,hm⟩
      obtain ⟨t,ht⟩ := hm
      have s := line_smooth hs ha
      refine ⟨fun u => (a u)⁻¹, fun i j => ⟨(s i j).2,(s i j).1⟩,by simp [(hs a ha).1],?_,
        ⟨t,(congrArg Inv.inv ht).trans (inv_inv m)⟩⟩
      intro u
      exact Submonoid.subset_closure ⟨a,ha,Or.inr ⟨u,by rw [inv_inv]⟩⟩
    obtain ⟨a,sa,e1,am,t,rfl⟩ := path
    have u := (smooth_const x).mul sa
    rw [← mul_assoc]
    exact (u.ev f).extend ((u.mul (smooth_const y)).ev g)
      (fun i => ih _ ((generate S).mul_mem hx (am i))) (by simpa [e1] using ne) t

lemma irreducible [Infinite B] (hs : integral S) (f g : MvPolynomial (Zt n) B)
    (h : ∀ x ∈ generate S, eval (coord x) (f*g) = 0) :
    (∀ x ∈ generate S, eval (coord x) f = 0) ∨ ∀ x ∈ generate S, eval (coord x) g = 0 := by
  by_cases z : ∀ x ∈ generate S, eval (coord x) f = 0
  · exact Or.inl z
  push Not at z
  obtain ⟨x,hx,ne⟩ := z
  right
  intro y hy
  simpa using dense hs f g h _ ((generate S).mul_mem (inverseWord x hx) hy) x hx ne
end IntegralSplit
end


set_option maxHeartbeats 3000000 in
private theorem deriveIntegral (curves : (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
    (∀ x:B, IsIntegral (⊥ : Subfield B) x) →
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    ∃ n:ℕ,
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∃ (w:Fin n→ X) (S:Set (Bˣ → (M B n)ˣ)),
    let pt:=fun x:(M B n)ˣ=>coord x.val x.inv
    let L:=Submonoid.closure {x:(M B n)ˣ | ∃ a∈S,x∈Set.range a ∨ x⁻¹∈Set.range a}
    ∃ G:Subgroup (M B n)ˣ,
    0 < n ∧ (∀ a∈S,a 1=1 ∧ ∀ i:Z n,∃ (d:ℕ) (f:Polynomial ℤ),∀ t:Bˣ,
      t.val ^ d * pt (a t) i=f.eval₂ (Int.castRingHom B) t.val) ∧
    (∀ x,x∈G ↔ (∀ f:MvPolynomial (Z n) B,(∀ y∈L,MvPolynomial.eval (pt y) f=0) →
      MvPolynomial.eval (pt x) f=0)) ∧ model G w D)) : (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
    (∀ x:B, IsIntegral (⊥ : Subfield B) x) →
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    ∃ n:ℕ,
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∃ (w:Fin n→ X) (G:Subgroup (M B n)ˣ) (S:Finset (MvPolynomial (Z n) ℤ)),
    0 < n ∧ model G w D ∧ ∀ g:(M B n)ˣ,
      (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0)) := by
  classical
  intro r B _ _ alg J X pair D h1 h2 h3 h4
  obtain ⟨n,w,S,G,hn,hs,hG,model⟩ := curves r B alg D h1 h2 h3 h4
  obtain ⟨F,hF⟩ := IntegralSplit.finiteCut alg (IntegralSplit.locus (n := n) S)
    (IntegralSplit.invariant hs)
  have inc : ∀ x ∈ IntegralSplit.generate (n := n) S, x ∈ G :=
    fun x hx => (hG x).mpr (fun f hf => hf x hx)
  have xfer (f : MvPolynomial (IntegralSplit.Zt n) B) :
      (∀ x ∈ G, MvPolynomial.eval (IntegralSplit.coord x) f = 0) ↔
      (∀ x ∈ IntegralSplit.generate (n := n) S, MvPolynomial.eval (IntegralSplit.coord x) f = 0) :=
    ⟨fun h x hx => h x (inc x hx),fun h x hx => (hG x).mp hx f h⟩
  refine ⟨n,w,G,F,hn,⟨?_,?_,model⟩,?_⟩
  · intro f g van
    exact (IntegralSplit.irreducible hs f g ((xfer _).mp van)).imp (xfer f).mpr (xfer g).mpr
  · intro x cl
    exact (hG x).mpr (fun f hf => cl f ((xfer f).mpr hf))
  intro x
  refine (hG x).trans (Iff.trans ?_ (hF (IntegralSplit.coord x)))
  constructor
  · intro h p hp
    exact h p fun y hy => hp _ ⟨y,hy,rfl⟩
  · intro h p hp
    apply h p
    rintro _ ⟨y,hy,rfl⟩
    exact hp y hy


private theorem integral_primeClosure (B : Type) [Field B]
    (x : AlgebraicClosure (⊥ : Subfield B)) :
    IsIntegral (⊥ : Subfield (AlgebraicClosure (⊥ : Subfield B))) x := by
  let P := (⊥ : Subfield B)
  let L := AlgebraicClosure P
  let i := algebraMap P L
  have h : ∀ y : P, i y ∈ (⊥ : Subfield L) := by
    intro y
    rw [← Subfield.map_bot i, Subfield.map_mem_map, ← Subfield.map_mem_map P.subtype,
      Subfield.map_bot]
    exact y.property
  let j : P →+* (⊥ : Subfield L) := i.codRestrict (⊥ : Subfield L) h
  exact IsIntegral.map_of_comp_eq j (RingHom.id L) rfl (Algebra.IsIntegral.isIntegral x)

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 450000 in
theorem Conjectures.LanglandsBridges.V4SplitChevalleyMatrixRealization : (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    ∃ n:ℕ,
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∃ (w:Fin n→ X) (G:Subgroup (M B n)ˣ),
    0 < n ∧ model G w D ∧
    (ringChar B ≠ 0 → ∃ S:Set (MvPolynomial (Z n) ℤ), ∀ g:(M B n)ˣ,
      (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0))) := by
  classical
  intro r B _ _ J X pair D ha hb hc hd
  let P := (⊥ : Subfield B)
  let L := AlgebraicClosure P
  let f : L →+* B := (IsAlgClosed.lift : L →ₐ[P] B).toRingHom
  obtain ⟨n,w,G,S,hn,hm,hcut⟩ := (deriveIntegral Conjectures.LanglandsBridges.V4IntegralCurvesRootRealization) r L (integral_primeClosure B) D ha hb hc hd
  let Z := Bool × Fin n × Fin n
  let S' : Finset (MvPolynomial Z L) := S.image (MvPolynomial.map (Int.castRingHom L))
  have cut_map (K : Type) [Field K] (φ : L →+* K) (z : Z → K) :
      (∀ h ∈ S', MvPolynomial.eval₂ φ z h = 0) ↔
        ∀ h ∈ S, MvPolynomial.eval₂ (Int.castRingHom K) z h = 0 := by
    have hx : φ.comp (Int.castRingHom L) = Int.castRingHom K := Subsingleton.elim _ _
    simp only [S', Finset.forall_mem_image, MvPolynomial.eval₂_map, hx]
    exact Iff.rfl
  obtain ⟨H,hH,hcutH⟩ := Conjectures.LanglandsBridges.V4SplitModelScalarExtension r L D n w G S' hn hm
    (fun g => (hcut g).trans (cut_map L (RingHom.id L) _).symm) B f
  refine ⟨n,w,H,hn,hH,fun _ => ⟨↑S, ?_⟩⟩
  intro g
  exact (hcutH g).trans (cut_map B f _)
