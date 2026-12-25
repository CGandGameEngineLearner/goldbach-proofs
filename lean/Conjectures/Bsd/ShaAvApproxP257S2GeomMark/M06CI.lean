import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M05CI

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

-- ==== SOURCE: OAI.NumberTheory.ShaAV.Inf.Pair ====
section
/-!
# Pairing infinitesimal points

We can pair arbitrary infinitesimal points to a point on the Segre product. To see
that all the homogeneous identities hold there, evaluate in one slot at a time.
After the first-slot evaluation, some coefficients may be in the infinitesimal ring.
Expand these coefficients in a complex basis.

-/

section
noncomputable section

namespace SAV.PV.Inf
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

open MvPolynomial hiding X eval
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R)

/-- Evaluating a relation with coefficients in `R` between complex forms. -/
lemma vanish_sum {σ : Type*} (s : Finset σ) (r : σ → R) {d : ℕ}
    (f : σ → X → ℂ) (hf : ∀ j ∈ s, f j ∈ X.forms d)
    (h : ∀ x, ∑ j ∈ s, f j x • r j = 0) :
    ∑ j ∈ s, p.form d (f j) * r j = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ R
  let t := s.biUnion fun j => (b.repr (r j)).support
  have hr j (hj : j ∈ s) :
      ∑ i ∈ t, b.coord i (r j) • b i = r j := by
    have ht : (b.repr (r j)).support ⊆ t := fun _ hi => Finset.mem_biUnion.mpr ⟨j,hj,hi⟩
    exact (Finsupp.sum_of_support_subset _ ht (fun i c => c • b i) (by simp)).symm.trans
      (b.linearCombination_repr _)

  calc
    _ = ∑ j ∈ s, ∑ i ∈ t, p.form d (b.coord i (r j) • f j) * b i :=
      Finset.sum_congr rfl fun j hj => calc
        _ = ∑ i ∈ t, p.form d (f j) * (b.coord i (r j) • b i) := by
              rw [← Finset.mul_sum, hr _ hj]
        _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [SAV.PV.Inf.form_smul p _ (hf j hj), mul_smul_comm, smul_mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ∑ j ∈ s, b.coord i (r j) • f j = 0 := by
        funext x
        have h' := congrArg (b.coord i) (h x)
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
          map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using h'
      rw [← Finset.sum_mul, ← SAV.PV.Inf.form_sum p s (fun j hj =>
        (X.forms d).smul_mem (b.coord i (r j)) (hf j hj)), hi, form_zero, zero_mul]

lemma transfer {σ : Type*} (i : σ → X.ι) (u : σ → R) {d : ℕ}
    {P : MvPolynomial σ ℂ} (hp : P.IsHomogeneous d)
    (h : ∀ x, aeval (fun j => algebraMap ℂ R (X.coord x (i j)) * u j) P = 0) :
    aeval (fun j => p.coord (i j) * u j) P = 0 := by
  let Q (m : σ →₀ ℕ) := rename i (monomial m (P.coeff m))
  have hq m (hm : m ∈ P.support) : (Q m).IsHomogeneous d :=
    (isHomogeneous_monomial _ (by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm))).rename_isHomogeneous
  let r (m : σ →₀ ℕ) := m.prod fun j n => u j ^ n
  have he (q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R) :
      aeval (fun j => q.coord (i j) * u j) P =
        ∑ m ∈ P.support, q.form d (X.ev (Q m)) * r m := by
    nth_rw 1 [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [SAV.PV.Inf.form_ev q (hq m hm)]
    simp [Q, aeval_rename, aeval_monomial, r, mul_pow, Finsupp.prod,
      Finset.prod_mul_distrib, mul_assoc]
  rw [he]
  refine SAV.PV.Inf.vanish_sum p _ _ _ (fun m hm => ⟨Q m, hq m hm, rfl⟩) (fun x => ?_)
  simpa only [SAV.PV.Inf.lift_form, Algebra.smul_def] using (he (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x)).symm.trans (h x)

variable {Y : PV}




/-- Pair of infinitesimal points on the Segre product. -/
def pair (q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) : Conjectures.Bsd.ShaAvApproxBaseV1.Inf (X.prod Y) R where
  base := (p.base, q.base)
  coord i := p.coord (ofLex (α := X.ι × Y.ι) i).1 * q.coord (ofLex (α := X.ι × Y.ι) i).2
  reduce i := by rw [map_mul, p.reduce, q.reduce]; rfl
  norm := by
    rw [Conjectures.Bsd.ShaAvApproxBaseV1.PVH.prod_lead X Y]
    change p.coord (X.lead p.base) * q.coord (Y.lead q.base) = 1
    simp [p.norm, q.norm]
  vanish := by
    intro d P hp h
    refine SAV.PV.Inf.transfer p _ _ hp (fun x => ?_)
    simp_rw [mul_comm (algebraMap ℂ R _)]
    refine SAV.PV.Inf.transfer q _ _ hp (fun y => ?_)
    simp_rw [mul_comm _ (algebraMap ℂ R (X.coord _ _)), ← map_mul]
    change aeval (fun i => Algebra.ofId ℂ R ((X.prod Y).coord (x,y) i)) P = 0
    rw [← comp_aeval_apply]
    have hh : aeval ((X.prod Y).coord (x,y)) P = 0 := by simpa using h (x,y)
    rw [hh, map_zero]

lemma pair_base (q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) :
    (p.pair q).base = (p.base,q.base) := rfl

lemma pair_coord (q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) (i : X.ι) (j : Y.ι) :
    (p.pair q).coord (toLex (α := X.ι × Y.ι) (i,j)) = p.coord i * q.coord j := rfl

lemma pair_map (q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) (f : R →ₐ[ℂ] S) :
    (p.pair q).map f = (p.map f).pair (q.map f) :=
  by dsimp only [pair, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map]; congr 1; funext _; exact map_mul f _ _

lemma pair_lift (x : X) (y : Y) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R).pair (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift Y y) = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift (X.prod Y) (x,y) :=
  by dsimp only [pair, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift]; exact Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq .. |>.mpr ⟨rfl, funext fun i => (map_mul (algebraMap ℂ R) (X.coord x (ofLex i).1) (Y.coord y (ofLex i).2)).symm⟩

lemma prod_coord_mul (q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf (X.prod Y) R) (i i' : X.ι) (j j' : Y.ι) :
    q.coord (toLex (α := X.ι × Y.ι) (i,j)) * q.coord (toLex (α := X.ι × Y.ι) (i',j')) =
      q.coord (toLex (α := X.ι × Y.ι) (i,j')) * q.coord (toLex (α := X.ι × Y.ι) (i',j)) := by
  let a : (X.prod Y).ι := toLex (i, j)
  let b : (X.prod Y).ι := toLex (i', j')
  let c : (X.prod Y).ι := toLex (i, j')
  let d : (X.prod Y).ι := toLex (i', j)
  have hP (k : (X.prod Y).ι) : (MvPolynomial.X k : MvPolynomial (X.prod Y).ι ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ k
  have hev : (X.prod Y).ev (MvPolynomial.X a * MvPolynomial.X b) =
      (X.prod Y).ev (MvPolynomial.X c * MvPolynomial.X d) := by
    rw [map_mul, map_mul,
        Conjectures.Bsd.ShaAvApproxBaseV1.PVH.ev_X,
        Conjectures.Bsd.ShaAvApproxBaseV1.PVH.ev_X,
        Conjectures.Bsd.ShaAvApproxBaseV1.PVH.ev_X,
        Conjectures.Bsd.ShaAvApproxBaseV1.PVH.ev_X]
    funext z
    change (X.coord z.1 i * Y.coord z.2 j) * (X.coord z.1 i' * Y.coord z.2 j') =
           (X.coord z.1 i * Y.coord z.2 j') * (X.coord z.1 i' * Y.coord z.2 j)
    ring
  have e := SAV.PV.Inf.aeval_coord_eq q ((hP a).mul (hP b)) ((hP c).mul (hP d)) hev
  rw [map_mul, map_mul] at e
  have hX (k : (X.prod Y).ι) : MvPolynomial.aeval (R := ℂ) q.coord (MvPolynomial.X k) = q.coord k := MvPolynomial.aeval_X q.coord k
  rw [hX a, hX b, hX c, hX d] at e
  exact e

end SAV.PV.Inf
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.NN.Tendsto ====
section
/-!
# Hilbert function asymptotics
-/

section


namespace SAV.AV

open Filter
open scoped Topology

variable [Conjectures.Bsd.ShaAvApproxBaseV1.NNData] [Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory] (X : AV)

/-- Shifted Hilbert asymptotics. -/
theorem tendsto_hilbert_shift (a b : ℕ) :
    Tendsto (fun n : ℕ =>
        (Module.finrank ℂ (X.forms (n + a)) : ℝ) / (↑(n + b) : ℝ) ^ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X))
      atTop (𝓝 (((Conjectures.Bsd.ShaAvApproxBaseV1.avE X) : ℝ) / (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X).factorial)) :=
  NN.tendsto_of_choose_bounds (fun n => Module.finrank ℂ (X.forms n)) (Conjectures.Bsd.ShaAvApproxBaseV1.avE X) (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) (Conjectures.Bsd.ShaAvApproxBaseV1.avJetSlack X)
    (Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory.hilbert_lower X) (Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory.hilbert_upper X) a b

/-- Hilbert asymptotics. -/
theorem tendsto_hilbert :
    Tendsto (fun n : ℕ => (Module.finrank ℂ (X.forms n) : ℝ) / (n : ℝ) ^ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X))
      atTop (𝓝 (((Conjectures.Bsd.ShaAvApproxBaseV1.avE X) : ℝ) / (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X).factorial)) :=
  X.tendsto_hilbert_shift 0 0

end SAV.AV
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.PV.Morphisms ====
section
/-! # Projective morphisms -/

section
noncomputable section


namespace SAV.PV

open Filter

/-- Induction on a form by adding and multiplying. -/
theorem form_induction (X : PV) {P : ℕ → (X → ℂ) → Prop}
    (const : ∀ c : ℂ, P 0 (fun _ => c))
    (var : ∀ i, P 1 (X.var i))
    (zero : ∀ d, P d 0)
    (add : ∀ {d f g}, P d f → P d g → P d (f + g))
    (mul : ∀ {d e f g}, P d f → P e g → P (d + e) (f * g))
    {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) : P d f := by
  induction d generalizing f with
  | zero =>
    rw [forms_zero, Submodule.mem_one] at hf
    obtain ⟨c,rfl⟩ := hf
    exact const c
  | succ d ih =>
    rw [← X.forms_mul d 1] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => mul (ih hf) ?_) (fun _ _ => add)
    rw [X.forms_one] at hg
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact var i
    | zero => exact zero _
    | add _ _ _ _ a b => exact add a b
    | smul c _ _ a => exact mul (const c) a

/-- The degree-d forms presenting φ run as a tuple with common scalar factor g. -/
def Presents (X Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : Prop :=
  ∀ i, g * (Y.var i ∘ φ) ∈ X.forms d


variable {X Y Z : PV} {φ : X → Y} {ψ : Y → Z}

theorem Presents.pull {d : ℕ} {g : X → ℂ} (h : X.Presents Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    g ^ n * (f ∘ φ) ∈ X.forms (d * n) := by
  refine Y.form_induction (P := fun n f => g ^ n * (f ∘ φ) ∈ X.forms (d*n))
    ?_ ?_ ?_ ?_ ?_ hf
  · intro c; rw [pow_zero, one_mul, mul_zero]; exact X.const_mem c
  · intro i; rw [pow_one, mul_one]; exact h i
  · intro n
    change g ^ n * 0 ∈ _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro n f f' h1 h2
    change g ^ n * ((f ∘ φ) + (f' ∘ φ)) ∈ _
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro n m f f' h1 h2
    change g ^ (n+m) * ((f ∘ φ) * (f' ∘ φ)) ∈ _
    rw [pow_add, mul_mul_mul_comm, Nat.mul_add]
    exact X.mul_mem h1 h2

theorem Reg.presents (h : X.Reg Y φ) (x : X) :
    ∃ d g, g x ≠ 0 ∧ X.Presents Y φ d g := h x

theorem SAV.PV.Reg.id (X : PV) : X.Reg X id := by
  intro x
  refine ⟨1,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact X.var_mem _


theorem SAV.PV.Reg.const (X Y : PV) (y : Y) : X.Reg Y (fun _ => y) := by
  intro x
  refine ⟨0,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact X.const_mem _

theorem Reg.comp (k : Y.Reg Z ψ) (h : X.Reg Y φ) : X.Reg Z (ψ ∘ φ) := by
  intro x
  obtain ⟨d,g,hx,hg⟩ := Reg.presents h x
  obtain ⟨e,t,hy,ht⟩ := k (φ x)
  refine ⟨d * e, g ^ e * (t ∘ φ), mul_ne_zero (pow_ne_zero _ hx) hy, fun i => ?_⟩
  rw [mul_assoc]
  exact hg.pull (ht i)

theorem Reg.tendsto (h : X.Reg Y φ) (x : X) : Tendsto φ (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X x) (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds Y (φ x)) := by
  obtain ⟨d,g,hx,hg⟩ := Reg.presents h x
  refine tendsto_def.mpr (fun s hs => (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.mem_nhds X).mpr ?_)
  obtain ⟨n,f,hf,hfx,hsub⟩ := (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.mem_nhds Y).mp hs
  exact ⟨_,_,hg.pull hf,mul_ne_zero (pow_ne_zero _ hx) hfx,
    fun _ hz => hsub (mul_ne_zero_iff.mp hz).2⟩


theorem Reg.continuous (h : X.Reg Y φ) : @Continuous X Y X.top Y.top φ :=
  by letI := X.top; letI := Y.top; exact continuous_iff_continuousAt.mpr fun x => SAV.PV.Reg.tendsto h x


theorem RegAt.comp {x : X} {f : Y → ℂ} (k : Y.RegAt (φ x) f) (h : X.Reg Y φ) :
    X.RegAt x (f ∘ φ) := by
  obtain ⟨d,g,hx,hg⟩ := Reg.presents h x
  obtain ⟨n,b,hb,hbx,hbf⟩ := k
  refine ⟨_,_, hg.pull hb,mul_ne_zero (pow_ne_zero _ hx) hbx,?_⟩
  rw [mul_assoc]
  exact hg.pull hbf

theorem Reg.isClosed_eq {φ' : X → Y} (h : X.Reg Y φ) (k : X.Reg Y φ') :
    @IsClosed X X.top {x | φ x = φ' x} := by
  rw [SAV.PV.isClosed_iff X]
  intro x van
  change φ x = φ' x
  obtain ⟨d,g,hx,hg⟩ := h x
  obtain ⟨e,t,kx,ht⟩ := k x
  refine Y.ext fun i j => ?_
  apply mul_left_cancel₀ (mul_ne_zero hx kx)
  have hvan := van _ _ ((X.forms (d+e)).sub_mem
    (X.mul_mem (hg i) (ht j)) (X.mul_mem (hg j) (ht i))) (by
      intro z hz
      change φ z = φ' z at hz
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, hz]
      exact sub_eq_zero.mpr (by ac_rfl))

  rw [mul_mul_mul_comm (g x) (t x), mul_mul_mul_comm (g x) (t x)]
  exact sub_eq_zero.mp hvan
end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.MultiDual ====
section
/-!
# Multi-dual numbers

For a set `σ`, use the square-zero algebra on `σ` infinitesimal directions. First-order
truncation of series defines an algebra map into this ring.
-/

section
noncomputable section


namespace SAV

open TrivSqZeroExt

/-- Multi-dual numbers. -/
abbrev MultiDual (σ : Type*) := TrivSqZeroExt ℂ (σ → ℂ)

namespace MultiDual
variable {σ ι : Type*}

instance : Aug (MultiDual σ) where
  res := fstHom ℂ ℂ (σ → ℂ)
  unit h := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

lemma res_eq (x : MultiDual σ) : Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res x = x.fst := rfl

lemma snd_mul_apply (x y : MultiDual σ) (j : σ) :
    (x * y).snd j = x.fst * y.snd j + y.fst * x.snd j := by
  rw [snd_mul, op_smul_eq_smul]
  simp

section
open MvPolynomial

lemma fst_aeval (f : MvPolynomial ι ℂ) (z : ι → MultiDual σ) :
    (aeval z f).fst = eval (fun i => (z i).fst) f := by
  rw [← res_eq, comp_aeval_apply]
  simp [res_eq]

lemma snd_aeval [Fintype ι] (f : MvPolynomial ι ℂ) (z : ι → MultiDual σ) (j : σ) :
    (aeval z f).snd j = dPol f (fun i => (z i).fst) (fun i => (z i).snd j) := by
  induction f using MvPolynomial.induction_on with
  | C => simp [algebraMap_eq_inl, dPol_C]
  | add f g hf hg => rw [map_add, snd_add, Pi.add_apply, hf, hg, dPol_add]
  | mul_X f i hf =>
    rw [map_mul, snd_mul_apply, hf, fst_aeval, aeval_X, dPol_mul, dPol_X, eval_X]

end

section
open MvPowerSeries

lemma coeff_linear_mul (f g : MvPowerSeries σ ℂ) (j : σ) :
    coeff (Finsupp.single j 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single j 1) g +
      constantCoeff g * coeff (Finsupp.single j 1) f := by
  simp only [← MVPSExt.constantCoeff_eulerPDeriv, Derivation.leibniz, smul_eq_mul, map_add, map_mul]

/-- First jet algebra homomorphism. -/
def trunc : MvPowerSeries σ ℂ →ₐ[ℂ] MultiDual σ where
  toFun f := (constantCoeff f, fun j => coeff (Finsupp.single j 1) f)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (funext fun _ => map_zero _)
  map_add' f g := TrivSqZeroExt.ext (map_add _ _ _) (funext fun _ => map_add _ _ _)
  map_one' := by
    classical
    exact TrivSqZeroExt.ext (by simp) (funext fun _ => by simp [coeff_one])
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · exact map_mul constantCoeff f g
    · funext j
      exact (coeff_linear_mul f g j).trans (snd_mul_apply (constantCoeff f, fun k => coeff (Finsupp.single k 1) f) (constantCoeff g, fun k => coeff (Finsupp.single k 1) g) j).symm
  commutes' c := by
    classical
    exact TrivSqZeroExt.ext (by change constantCoeff (MvPowerSeries.C c) = c; exact constantCoeff_C c) (funext fun j => by change coeff (Finsupp.single j 1) (MvPowerSeries.C c) = 0; rw [coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)])

end
end MultiDual
end SAV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Taylor.Weight ====
section
section
noncomputable section
namespace SAV.Taylor

section Simplex

variable (σ : Type*) (n : ℕ)

/-- Count monomials of a given exact total degree. -/
theorem card_degree_eq [Finite σ] :
    Nat.card {d : σ →₀ ℕ // d.degree = n} = (Nat.card σ).multichoose n := by
  classical
  letI := Fintype.ofFinite σ
  let s := (Finset.univ (α := σ)).finsuppAntidiag n
  let e : {d : σ →₀ ℕ // d.degree = n} ≃ s :=
    Equiv.subtypeEquivRight fun d ↦ by
      change d.degree = n ↔ d ∈ s
      simp [s, Finsupp.degree_eq_sum, Finset.mem_finsuppAntidiag]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [s, Finset.card_finsuppAntidiag_nat_eq_multichoose]

private def simplexEquiv :
    {d : σ →₀ ℕ // d.degree ≤ n} ≃
      Σ k : Fin (n + 1), {d : σ →₀ ℕ // d.degree = k.val} where
  toFun := fun ⟨d, hd⟩ ↦ ⟨⟨d.degree, Nat.lt_succ_of_le hd⟩, ⟨d, rfl⟩⟩
  invFun := fun ⟨k, ⟨d, hd⟩⟩ ↦ ⟨d, hd.trans_le (Nat.le_of_lt_succ k.isLt)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨d, hd⟩⟩
    change d.degree = k at hd
    subst k; rfl

theorem card_degree_le [Finite σ] :
    Nat.card {d : σ →₀ ℕ // d.degree ≤ n} =
      (n + Nat.card σ).choose (Nat.card σ) := by
  haveI (k : ℕ) : Finite {d : σ →₀ ℕ // d.degree = k} := Finsupp.finite_of_degree_eq k
  rw [Nat.card_congr (simplexEquiv σ n), Nat.card_sigma]
  simp only [card_degree_eq]
  rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_multichoose]

theorem card_idx_one [Finite σ] :
    Nat.card (idx (1 : σ → ℕ) n) = (n + Nat.card σ).choose (Nat.card σ) := by
  rw [Nat.card_congr (idx.equivSubtype _ n), ← card_degree_le, Finsupp.degree_eq_weight_one]
  rfl

end Simplex

variable {σ : Type*} (z : σ) {e m : ℕ}

variable (e) in
theorem weight_weights_of_zero {d : σ →₀ ℕ} (hz : d z = 0) :
    d.weight (weights z e) = e * d.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i ≠ z := fun h ↦ (Finsupp.mem_support_iff.mp hi) (h ▸ hz)
  dsimp only
  rw [weights_of_ne _ hne, smul_eq_mul, mul_comm]

variable (e) in
theorem weight_weights (d : σ →₀ ℕ) :
    d.weight (weights z e) = d z + e * (d.erase z).degree := by
  conv_lhs => rw [← Finsupp.single_add_erase z d]
  rw [map_add, Finsupp.weight_single, weights_self, smul_eq_mul, mul_one,
    weight_weights_of_zero z e Finsupp.erase_same]

private def splitExp (he : 0 < e) : (σ →₀ ℕ) ≃ Fin e × (σ →₀ ℕ) where
  toFun d := (⟨d z % e, Nat.mod_lt _ he⟩, d.update z (d z / e))
  invFun p := p.2.update z (p.1.val + e * p.2 z)
  left_inv d := by
    classical
    simp [Nat.mod_add_div]
  right_inv := by
    classical
    rintro ⟨r, d⟩
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
      Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt r.isLt]

private theorem weight_iff (he : 0 < e) (hm : 0 < m) (d : σ →₀ ℕ) :
    d.weight (weights z e) ≤ e * m - 1 ↔ (splitExp z he d).2.degree ≤ m - 1 := by
  have key : d.weight (weights z e) / e = (splitExp z he d).2.degree := by
    rw [weight_weights, Nat.add_mul_div_left _ _ he]
    change _ = (d.update z (d z / e)).degree
    rw [Finsupp.update_eq_single_add_erase, map_add, Finsupp.degree_single]
  have hp := Nat.mul_pos he hm
  rw [← key]
  have := Nat.div_lt_iff_lt_mul (x := d.weight (weights z e)) (y := m) he
  rw [mul_comm m] at this
  omega

private def packetEquiv (he : 0 < e) (hm : 0 < m) :
    idx (weights z e) (e * m - 1) ≃ Fin e × {d : σ →₀ ℕ // d.degree ≤ m - 1} := by
  refine (idx.equivSubtype _ _).trans ?_
  let q := {p : Fin e × (σ →₀ ℕ) // p.2.degree ≤ m - 1}
  refine Equiv.trans (β := q) ((splitExp z he).subtypeEquiv (weight_iff z he hm)) ?_
  exact
    { toFun := fun ⟨(r, d), hd⟩ ↦ (r, ⟨d, hd⟩)
      invFun := fun (r, ⟨d, hd⟩) ↦ ⟨(r, d), hd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Packet cardinality at cutoff `e*m - 1` for the standard weights. -/
theorem card_idx_weights [Finite σ] (he : 0 < e) (hm : 0 < m) :
    Nat.card (idx (weights z e) (e * m - 1)) =
      e * (m - 1 + Nat.card σ).choose (Nat.card σ) := by
  rw [Nat.card_congr (packetEquiv z he hm), Nat.card_prod, Nat.card_fin, card_degree_le]

/-- Variant using finite ordinal variables and last-index test. -/
theorem card_idx_last {g : ℕ} (hg : 0 < g) (he : 0 < e) (hm : 0 < m) :
    Nat.card (idx (fun i : Fin g ↦ if i.val + 1 = g then 1 else e) (e * m - 1)) =
      e * (m - 1 + g).choose g := by
  let i : Fin g := ⟨g - 1, by omega⟩
  have hw : (fun j : Fin g ↦ if j.val + 1 = g then 1 else e) = weights i e := by
    funext j
    have : j.val + 1 = g ↔ j = i := by
      rw [Fin.ext_iff]
      change _ ↔ j.val = g - 1
      omega
    simp only [weights_apply, this]
  rw [hw, card_idx_weights i he hm, Nat.card_fin]

end SAV.Taylor
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Upper ====
section
/-!
# Upper Hilbert bound from interpolation

For large fixed `M`, to span forms of degree `M+n*d`, multiply monomials
in the cutting equations by separator forms. There is a correction term:
for monomials of exact degree `n` use all forms of degree `M`.
-/

namespace SAV.CI

open Module

variable {X : PV} {g M d : ℕ} {f : Fin g → X → ℂ}
  (hM : ∀ k, Conjectures.Bsd.ShaAvApproxBaseV1.CI.Interp X d f (M+k*d))

/-- Equation monomial. -/
private noncomputable def mon (f : Fin g → X → ℂ) (a : Fin g →₀ ℕ) : X → ℂ :=
  ∏ i, f i ^ a i

private lemma mon_step (a : Fin g →₀ ℕ) (j : Fin g) :
    mon f (Finsupp.single j 1 + a) = f j * mon f a := by
  simp only [mon, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Finsupp.single_apply]
  simp

open Classical in
private lemma interp_le {m : ℕ} (h : Conjectures.Bsd.ShaAvApproxBaseV1.CI.Interp X d f m)
    {s : zeros f → X → ℂ} (hs : ∀ x, s x ∈ X.forms m)
    (he : ∀ x y : zeros f, s x y = if y = x then 1 else 0)
    (P : Submodule ℂ (X → ℂ))
    (hsep : ∀ x, s x ∈ P)
    (hmul : ∀ i q, q ∈ X.forms (m-d) → q * f i ∈ P) :
    X.forms m ≤ P := by
  letI := h.finite.fintype
  intro v hv
  let u := ∑ x : zeros f, v x • s x
  have hu : u ∈ X.forms m :=
    Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hs x)
  have hup : u ∈ P := P.sum_mem fun x _ => P.smul_mem _ (hsep x)
  suffices v - u ∈ P from (P.sub_mem_iff_left hup).mp this
  have heq (y : zeros f) : u y = v y := by simp [u, Finset.sum_apply, he]
  refine Submodule.span_le.mpr ?_ (h.kernel (Submodule.sub_mem _ hv hu)
    (fun y hy => sub_eq_zero.mpr (heq ⟨y,hy⟩).symm))
  rintro _ ⟨i, q, hq, rfl⟩
  exact hmul i q hq

include hM

open Classical in
private lemma forms_le (n : ℕ) {s : ℕ → zeros f → X → ℂ}
    (hs : ∀ k x, s k x ∈ X.forms (M+k*d))
    (he : ∀ k (x y : zeros f), s k x y = if y = x then 1 else 0)
    {ι : Type*} (b : Basis ι ℂ (X.forms M))
    (P : Submodule ℂ (X → ℂ))
    (hsep : ∀ a : Fin g →₀ ℕ, a.degree ≤ n →
      ∀ x, s (n-a.degree) x * mon f a ∈ P)
    (hbase : ∀ a : Fin g →₀ ℕ, a.degree = n →
      ∀ j, (b j).val * mon f a ∈ P) :
    X.forms (M+n*d) ≤ P := by
  suffices ∀ k (a : Fin g →₀ ℕ), k + a.degree = n →
      X.forms (M+k*d) ≤ P.comap (LinearMap.mulRight ℂ (mon f a)) by
    intro v hv
    have h : v * mon f 0 ∈ P := this n 0 (by simp) hv
    simpa [mon] using h
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [zero_mul, add_zero, ← Submodule.map_subtype_top (X.forms M),
      Submodule.map_le_iff_le_comap, ← b.span_eq, Submodule.span_le, Set.range_subset_iff]
    exact hbase a (by omega)
  | succ k ih =>
    intro a ha
    refine interp_le (hM _) (hs _) (he _) _ ?_ ?_
    · have h := hsep a (by omega)
      rwa [show n-a.degree = k+1 by omega] at h
    intro i q hq
    rw [Nat.succ_mul, ← add_assoc, Nat.add_sub_cancel] at hq
    change q * f i * mon f a ∈ P
    rw [mul_assoc, ← mon_step]
    exact ih _ (by rw [map_add, Finsupp.degree_single, ← add_assoc, ha]) hq

lemma upper (n : ℕ) :
    finrank ℂ (X.forms (M+n*d)) ≤
      (zeros f).ncard * (n+g).choose g +
      finrank ℂ (X.forms M) * g.multichoose n := by
  classical
  choose s hs he using fun k (x : zeros f) =>
    (hM k).surj (fun y => if y = x then 1 else 0)
  let b := Module.finBasis ℂ (X.forms M)
  let I := {a : Fin g →₀ ℕ // a.degree ≤ n}
  let J := {a : Fin g →₀ ℕ // a.degree = n}
  let K := Fin (finrank ℂ (X.forms M))
  let w : (zeros f × I) ⊕ (K × J) → X → ℂ := Sum.elim
    (fun (x,a) => s (n-a.val.degree) x * mon f a.val)
    (fun (j,a) => (b j).val * mon f a.val)
  have hw : X.forms (M+n*d) ≤ Submodule.span ℂ (Set.range w) :=
    forms_le hM n hs he b _
      (fun a ha x => Submodule.subset_span ⟨Sum.inl (x,⟨a,ha⟩), rfl⟩)
      (fun a ha j => Submodule.subset_span ⟨Sum.inr (j,⟨a,ha⟩), rfl⟩)
  haveI : Finite I := Finsupp.finite_of_degree_le n
  haveI : Finite J := Finsupp.finite_of_degree_eq n
  haveI : Finite (zeros f) := (hM n).finite
  have := Module.Finite.span_of_finite ℂ (Set.finite_range w)
  letI := Fintype.ofFinite ((zeros f × I) ⊕ (K × J))
  have h := (Submodule.finrank_mono hw).trans (finrank_range_le_card w)
  rwa [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_prod, Nat.card_prod,
    Nat.card_fin, Taylor.card_degree_le, Taylor.card_degree_eq, Nat.card_fin] at h

end SAV.CI
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Inf.Push ====
section
/-!
# Functoriality of infinitesimal points
-/

section
noncomputable section

namespace SAV.PV.Inf
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

open MvPolynomial hiding X eval
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R)
variable {Y Z : PV} {φ : X → Y} {ψ : Y → Z}

private lemma eval_poly_aff_eq {P : MvPolynomial X.ι ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (x : X) (i : X.ι) :
    P.eval (X.aff x i) = (X.coord x i)⁻¹ ^ d * X.ev P x := by
  rw [show X.aff x i = (X.coord x i)⁻¹ • X.coord x from funext fun _ => by
        rw [PV.aff, div_eq_mul_inv, mul_comm]; rfl,
    hp.eval_smul, X.ev_apply]

/-- Apply a regular map to an infinitesimal point by evaluating affine coordinates. -/
def push (h : X.Reg Y φ) : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R where
  base := φ p.base
  coord := fun j => p.eval (fun x => Y.aff (φ x) (Y.lead (φ p.base)) j)
  reduce j := by rw [SAV.PV.Inf.res_eval]; change Y.coord (φ p.base) j / Y.coord (φ p.base) (Y.lead (φ p.base)) = Y.coord (φ p.base) j; rw [SAV.PV.coord_lead, div_one]
  norm := by
    rw [← SAV.PV.Inf.eval_one p]
    apply SAV.PV.Inf.eval_congr p
    have he := SAV.PV.eventually_ne_zero Y (x := φ p.base)
      (Y.var_mem (Y.lead (φ p.base))) (by change Y.coord (φ p.base) (Y.lead (φ p.base)) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero)
    exact ((SAV.PV.Reg.tendsto h p.base).eventually he).mono fun x hx => div_self hx
  vanish := by
    intro d P hp hp0
    rw [← SAV.PV.Inf.eval_poly p (f := fun x => Y.aff (φ x) (Y.lead (φ p.base)))
      (fun j => SAV.PV.RegAt.comp (Y.regAt_aff (by change Y.coord (φ p.base) (Y.lead (φ p.base)) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero) j) h)]
    apply SAV.PV.Inf.eval_eq_zero p
    exact Filter.Eventually.of_forall fun x => by
      rw [eval_poly_aff_eq hp, Y.ev_apply, hp0, mul_zero]

lemma push_base (h : X.Reg Y φ) : (p.push h).base = φ p.base := rfl

lemma push_coord (h : X.Reg Y φ) (j : Y.ι) :
    (p.push h).coord j = p.eval (fun x => Y.aff (φ x) (Y.lead (φ p.base)) j) := rfl

lemma push_eval (h : X.Reg Y φ) {f : Y → ℂ} (hf : Y.RegAt (φ p.base) f) :
    (p.push h).eval f = p.eval (f ∘ φ) := by
  obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction hf
  apply (SAV.PV.Inf.unit_aeval_coord (p.push h) hx).mul_left_cancel
  rw [SAV.PV.Inf.mul_eval_eq (p.push h) hf hp hq he]
  let z (x : X) := Y.aff (φ x) (Y.lead (φ p.base))
  have hz : ∀ j, X.RegAt p.base (fun x => z x j) := fun j =>
    SAV.PV.RegAt.comp (Y.regAt_aff (by change Y.coord (φ p.base) (Y.lead (φ p.base)) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero) j) h
  rw [show (p.push h).coord = fun j => p.eval (fun x => z x j) by rfl,
    ← SAV.PV.Inf.eval_poly p hz, ← SAV.PV.Inf.eval_poly p hz,
    ← SAV.PV.Inf.eval_mul p (regAt_eval_poly hz _) (SAV.PV.RegAt.comp hf h)]
  congr 1
  funext x
  rw [Pi.mul_apply, eval_poly_aff_eq hp, eval_poly_aff_eq hq, ← he, mul_assoc]; rfl

lemma push_aff (h : X.Reg Y φ) {i : Y.ι} (hi : Y.coord (φ p.base) i ≠ 0) (j : Y.ι) :
    (p.push h).aff i j = p.eval (fun x => Y.aff (φ x) i j) := by
  rw [← SAV.PV.Inf.eval_aff (p.push h) hi, push_eval _ _ (Y.regAt_aff hi j)]; rfl

lemma push_push (h : X.Reg Y φ) (k : Y.Reg Z ψ) :
    (p.push h).push k = p.push (SAV.PV.Reg.comp k h) := by
  apply (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr
  exact ⟨rfl, funext fun j => SAV.PV.Inf.push_eval p h (SAV.PV.RegAt.comp (Z.regAt_aff (by change Z.coord (ψ (φ p.base)) (Z.lead (ψ (φ p.base))) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero) j) k)⟩

lemma push_id : p.push (SAV.PV.Reg.id X) = p := by
  apply (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr
  exact ⟨rfl, funext fun j => (SAV.PV.Inf.eval_aff p (by change X.coord p.base (X.lead p.base) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero) j).trans (by dsimp only [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff, id]; rw [p.norm, Ring.inverse_one, mul_one])⟩

lemma push_const (y : Y) : p.push (SAV.PV.Reg.const X Y y) = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift Y y := by
  apply (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr
  exact ⟨rfl, funext fun j => (SAV.PV.Inf.eval_const p _).trans (by change algebraMap ℂ R (Y.coord y j / Y.coord y (Y.lead y)) = algebraMap ℂ R (Y.coord y j); rw [SAV.PV.coord_lead, div_one])⟩

lemma push_congr {φ' : X → Y} {h : X.Reg Y φ} {h' : X.Reg Y φ'} (e : φ = φ') :
    p.push h = p.push h' := by cases e; rfl

lemma map_push (h : X.Reg Y φ) (f : R →ₐ[ℂ] S) :
    (p.map f).push h = (p.push h).map f :=
  (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr ⟨rfl, funext fun _ => SAV.PV.Inf.map_eval p _ _⟩

lemma lift_push (x : X) (h : X.Reg Y φ) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R).push h = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift Y (φ x) := by
  apply (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr
  exact ⟨rfl, funext fun j => (SAV.PV.Inf.lift_eval x _).trans (by change algebraMap ℂ R (Y.coord (φ x) j / Y.coord (φ x) (Y.lead (φ x))) = algebraMap ℂ R (Y.coord (φ x) j); rw [SAV.PV.coord_lead, div_one])⟩

/-- Factor converting evaluation of pulled forms into evaluation on the pushed point. -/
def factor (Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : R :=
  p.form d (g * (Y.var (Y.lead (φ p.base)) ∘ φ))

lemma res_factor (φ : X → Y) (d : ℕ) (g : X → ℂ) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (SAV.PV.Inf.factor p Y φ d g) = g p.base := by dsimp only [factor]; rw [SAV.PV.Inf.res_form]; change g p.base * Y.coord (φ p.base) (Y.lead (φ p.base)) = g p.base; rw [SAV.PV.coord_lead, mul_one]

/-- Evaluations transform homogeneously for a presenting map. -/
lemma form_pull (h : X.Reg Y φ) {d : ℕ} {g : X → ℂ} (hg : X.Presents Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    p.form (d*n) (g ^ n * (f ∘ φ)) =
      SAV.PV.Inf.factor p Y φ d g ^ n * (p.push h).form n f := by
  let i := Y.lead (φ p.base)
  let l := X.lead p.base
  have hi : Y.coord (φ p.base) i ≠ 0 := by show Y.coord (φ p.base) (Y.lead (φ p.base)) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero
  have hG := regAt_form_div (hg i) (show X.coord p.base l ≠ 0 by show X.coord p.base (X.lead p.base) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero)
  have hF := regAt_form_div hf hi
  unfold factor Conjectures.Bsd.ShaAvApproxBaseV1.Inf.form
  rw [push_base, SAV.PV.Inf.push_eval p h hF, ← SAV.PV.Inf.eval_pow p hG, ← SAV.PV.Inf.eval_mul p (SAV.PV.RegAt.pow hG n) (SAV.PV.RegAt.comp hF h)]
  apply SAV.PV.Inf.eval_congr p
  refine ((SAV.PV.Reg.tendsto h p.base).eventually (SAV.PV.eventually_ne_zero Y (Y.var_mem i) hi)).mono ?_
  intro x hx
  change Y.coord (φ x) i ≠ 0 at hx
  change g x ^ n * f (φ x) / X.coord x l ^ (d*n) =
    (g x * Y.coord (φ x) i / X.coord x l ^ d) ^ n *
      (f (φ x) / Y.coord (φ x) i ^ n)
  rw [div_pow, mul_pow, pow_mul, div_mul_eq_mul_div, mul_assoc (g x ^ n),
    mul_div_cancel₀ _ (pow_ne_zero _ hx)]

lemma form_presents (h : X.Reg Y φ) {d : ℕ} {g : X → ℂ} (hg : X.Presents Y φ d g)
    (i : Y.ι) :
    p.form d (g * (Y.var i ∘ φ)) =
      SAV.PV.Inf.factor p Y φ d g * (p.push h).coord i := by
  simpa only [pow_one, Nat.mul_one, SAV.PV.Inf.form_var] using SAV.PV.Inf.form_pull p h hg (Y.var_mem i)

end SAV.PV.Inf
end
end
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
