import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation

/-!
The two Hilbert functions of the projected model. Work first over the
rational function field, then transport ranks to the geometric chart.
Only the section-space hypotheses enter. In particular no assertion
about singular fibres or descent at nodes is required.
-/

open MvPolynomial Module
open scoped Pointwise
open Conjectures.CenterManuscripts.ModelProjectionEquation
noncomputable section
namespace ChartRanks

abbrev Exp (k : ℕ) := {w : Fin 2 →₀ ℕ | (w.sum fun _ e => e) ≤ k}
abbrev Triangle (k : ℕ) := (i : Fin (k+1)) × Fin (i.val+1)

lemma weight (w : Fin 2 →₀ ℕ) : (w.sum fun _ e => e) = w 0 + w 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

def rows (k : ℕ) : Exp k ≃ Triangle k where
  toFun w := ⟨⟨w.val 0+w.val 1,by have h := w.property;simp only [Exp,Set.mem_ofPred,weight] at h;omega⟩,
    ⟨w.val 0,by simp⟩⟩
  invFun t := ⟨Finsupp.equivFunOnFinite.symm ![t.2.val,t.1.val-t.2.val],by
    simp [Exp,weight]
    omega⟩
  left_inv w := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv t := by
    rcases t with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    change j < i+1 at hj
    have e : j + (i-j) = i := by omega
    simp [e]
    apply (Fin.heq_ext_iff (by simp [e])).mpr
    simp

instance expFinite (k : ℕ) : Fintype (Exp k) := Fintype.ofEquiv _ (rows k).symm

lemma card_exp (k : ℕ) : Fintype.card (Exp k) = (k+2).choose 2 := by
  rw [Fintype.card_congr (rows k)]
  simp only [Triangle,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => j+1),Nat.choose_two_right,← Finset.sum_range_id,
    Finset.sum_range_succ' (fun i => i) (k+1)]
  simp

abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Trunc (K : Type) [Field K] (k : ℕ) := restrictTotalDegree (Fin 2) K k

lemma dim_trunc (K : Type) [Field K] (k : ℕ) : finrank K (Trunc K k) = (k+2).choose 2 :=
  (finrank_eq_card_basis (basisRestrictSupport K {w : Fin 2 →₀ ℕ | (w.sum fun _ e => e) ≤ k})).trans
    (card_exp k)

section Plane
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def ev (u : Fin 2 → A) (k : ℕ) : Trunc K k →ₗ[K] A :=
  (aeval u).toLinearMap.domRestrict (Trunc K k)

def term (u : Fin 2 → A) (w : Fin 2 →₀ ℕ) : A := w.prod (fun i n => u i^n)

lemma span_terms (u : Fin 2 → A) (k : ℕ) :
    LinearMap.range (ev (K:=K) u k) =
      Submodule.span K (Set.range fun w : Exp k => term u w.val) := by
  rw [ev,LinearMap.range_domRestrict]
  change Submodule.map _ (restrictSupport K {w : Fin 2 →₀ ℕ | (w.sum fun _ e => e) ≤ k}) = _
  rw [restrictSupport_eq_span,Submodule.map_span,Set.image_image]
  congr 1
  ext x
  simp [Set.mem_range,term,aeval_monomial]

lemma hilbert {u : Fin 2 → A} {g : Poly K} (hg : g ≠ 0)
    (ker : ∀ p : Poly K, aeval u p = 0 ↔ g ∣ p)
    (k : ℕ) (hk : g.totalDegree ≤ k) :
    finrank K (LinearMap.range (ev (K:=K) u k)) + (k+2-g.totalDegree).choose 2 =
      (k+2).choose 2 := by
  let d := k-g.totalDegree
  let m : Trunc K d →ₗ[K] Trunc K k := {
    toFun := fun p => ⟨g*p.val,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_mul _ _).trans ((Nat.add_le_add_left
        ((mem_restrictTotalDegree _ _ _).mp p.property) _).trans (by unfold d;omega)))⟩
    map_add' := by intros;ext1;simp [mul_add]
    map_smul' := by intros;ext1;simp }
  have inj : Function.Injective m := by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ hg (congrArg Subtype.val h))
  have kr : LinearMap.ker (ev (K:=K) u k) = LinearMap.range m := by
    ext p
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change aeval u p.val = 0 ↔ _
    rw [ker]
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨⟨q,(mem_restrictTotalDegree _ _ _).mpr ?_⟩,Subtype.ext hq.symm⟩
      by_cases hz : q = 0
      · simp [hz]
      have hb := (mem_restrictTotalDegree _ _ _).mp p.property
      rw [hq,totalDegree_mul_of_isDomain hg hz] at hb
      unfold d
      omega
    · rintro ⟨q,rfl⟩
      exact ⟨q.val,rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker (ev (K:=K) u k)
  rw [kr,LinearMap.finrank_range_of_inj inj,dim_trunc,dim_trunc,
    show d+2=k+2-g.totalDegree by unfold d;omega] at h
  exact h
end Plane


section Compare
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- All functions and generic sections are represented using powers of
one denominator. This property survives every polynomial operation. -/
def Match (f : Poly K →ₐ[K] A) (g : Poly K →ₐ[K] B) (D : Poly K)
    (x : A) (y : B) : Prop :=
  ∃ (j : ℕ) (p : Poly K), x*(f D)^j = f p ∧ y*(g D)^j = g p

variable {f : Poly K →ₐ[K] A} {g : Poly K →ₐ[K] B} {D : Poly K}
variable {x x' : A} {y y' : B}

lemma Match.const (c : K) :
    Match f g D (algebraMap K A c) (algebraMap K B c) := by
  refine ⟨0,algebraMap K (Poly K) c,?_⟩
  simp only [pow_zero,mul_one,AlgHom.commutes,and_self]

lemma Match.add (h : Match f g D x y) (h' : Match f g D x' y') :
    Match f g D (x+x') (y+y') := by
  obtain ⟨n,p,a,b⟩ := h
  obtain ⟨m,q,c,d⟩ := h'
  refine ⟨n+m,p*D^m+q*D^n,?_⟩
  simp only [map_add,map_mul,map_pow,pow_add,← a,← b,← c,← d]
  constructor <;> ring

lemma Match.mul (h : Match f g D x y) (h' : Match f g D x' y') :
    Match f g D (x*x') (y*y') := by
  obtain ⟨n,p,a,b⟩ := h
  obtain ⟨m,q,c,d⟩ := h'
  refine ⟨n+m,p*q,?_⟩
  simp only [map_mul,pow_add,← a,← b,← c,← d]
  constructor <;> ring

lemma Match.eval {ι : Type} {v : ι → A} {w : ι → B}
    (h : ∀ i, Match f g D (v i) (w i)) (p : MvPolynomial ι K) :
    Match f g D (aeval v p) (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,aeval_C]; exact Match.const c
  | add _ _ hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X _ i hp => rw [map_mul,map_mul,aeval_X,aeval_X]; exact hp.mul (h i)

lemma Match.zero (h : Match f g D x y)
    (ker : ∀ p : Poly K, f p = 0 ↔ g p = 0)
    (hf : ∀ a : A, a*f D = 0 → a = 0)
    (hg : ∀ b : B, b*g D = 0 → b = 0) : x = 0 ↔ y = 0 := by
  have cancel {T : Type} [CommRing T] {e z : T} (n : ℕ)
      (h : ∀ t, t*e=0 → t=0) : z*e^n=0 ↔ z=0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      exact ⟨fun a => ih.mp (h _ a),fun a => by rw [a,zero_mul,zero_mul]⟩
  obtain ⟨j,p,a,b⟩ := h
  rw [← cancel j hf,← cancel j hg,a,b,ker]

lemma rank_compare {ι : Type} [Fintype ι] {v : ι → A} {w : ι → B}
    (h : ∀ i, Match f g D (v i) (w i))
    (ker : ∀ p : Poly K, f p = 0 ↔ g p = 0)
    (hf : ∀ a : A, a*f D = 0 → a = 0)
    (hg : ∀ b : B, b*g D = 0 → b = 0) :
    finrank K (Submodule.span K (Set.range v)) =
      finrank K (Submodule.span K (Set.range w)) := by
  have ke : LinearMap.ker (Fintype.linearCombination K v) =
      LinearMap.ker (Fintype.linearCombination K w) := by
    ext c
    simp only [LinearMap.mem_ker,Fintype.linearCombination_apply,Algebra.smul_def]
    have t := Match.eval h (∑ i, C (c i) * X i : MvPolynomial ι K)
    simp only [map_sum,map_mul,aeval_C,aeval_X] at t
    exact t.zero ker hf hg
  have a := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination K v)
  have b := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination K w)
  rw [ke,Fintype.range_linearCombination] at a
  rw [Fintype.range_linearCombination] at b
  exact Nat.add_right_cancel (a.trans b.symm)

lemma eval_at {Y ι : Type} (w : ι → Y → K) (p : MvPolynomial ι K) (y : Y) :
    aeval w p y = aeval (fun i => w i y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,aeval_C];rfl
  | add _ _ hp hq => rw [map_add,map_add,Pi.add_apply,hp,hq]
  | mul_X _ i hp => rw [map_mul,map_mul,aeval_X,aeval_X,Pi.mul_apply,hp]
end Compare


section Curve
variable (cd : CurveData)
abbrev PF (cd : CurveData) := PlaneFunc cd.L (fE cd.L cd.l)
abbrev PF₀ (cd : CurveData) := PlaneFunc cd.F (fE cd.F cd.l)
local instance primeL (cd : CurveData) :
    (Ideal.span {fE cd.L cd.l}).IsPrime := planeCoord_isPrime cd.fL_irred
local instance primeF (cd : CurveData) :
    (Ideal.span {fE cd.F cd.l}).IsPrime := planeCoord_isPrime cd.fF_irred

def val (a : AList) (u : cd.L × cd.L) := aeval ![u.1,u.2] (mpoly a)
abbrev Y (cd : CurveData) := {u : cd.L × cd.L | val cd cd.l u = 0 ∧ val cd cd.D u ≠ 0}
def sectionVal (i : Fin cd.n) (u : Y cd) := val cd (cd.r i) u.val / val cd cd.D u.val
def generic : Poly cd.L →ₐ[cd.L] PF cd :=
  aeval ![cd.coordX cd.L cd.fL_irred,cd.coordY cd.L cd.fL_irred]
def points : Poly cd.L →ₐ[cd.L] (Y cd → cd.L) :=
  aeval ![fun u => u.val.1,fun u => u.val.2]

lemma at_point (p : Poly cd.L) (u : Y cd) :
    points cd p u = aeval ![u.val.1,u.val.2] p := by
  rw [points,eval_at]
  congr 1
  ext i
  fin_cases i <;> simp

lemma extK (a : AList) (u : cd.L × cd.L) :
    aeval ![u.1,u.2] (fE cd.L a) = val cd a u := by
  rw [aeval_eq_eval,fE,eval_map,val,aeval_def]
  congr 1
  exact Subsingleton.elim _ _

lemma points_val (a : AList) (u : Y cd) :
    points cd (fE cd.L a) u = val cd a u.val := by
  rw [at_point,extK]

lemma gen_inj (x : PF cd) (h : x * generic cd (fE cd.L cd.D) = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_right (cd.evalC_D_ne_zero cd.L cd.fL_irred)

lemma pts_inj (x : Y cd → cd.L) (h : x * points cd (fE cd.L cd.D) = 0) : x = 0 := by
  funext u
  have eq := congrFun h u
  rw [Pi.mul_apply,Pi.zero_apply,points_val] at eq
  exact (mul_eq_zero.mp eq).resolve_right u.property.2

lemma same_kernel (p : Poly cd.L) : generic cd p = 0 ↔ points cd p = 0 := by
  have eq : generic cd p = 0 ↔ fE cd.L cd.l ∣ p :=
    cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _
  rw [eq]
  constructor
  · rintro ⟨q,rfl⟩
    funext u
    rw [map_mul,Pi.mul_apply,points_val,u.property.1,zero_mul,Pi.zero_apply]
  · intro hp
    have never : ¬ fE cd.L cd.l ∣ fE cd.L cd.D :=
      fun h => cd.evalC_D_ne_zero cd.L cd.fL_irred
        ((cd.evalPoly_eq_zero_iff cd.L cd.fL_irred _).mpr h)
    apply ((Irreducible.prime cd.fL_irred).dvd_or_dvd (b:=p)
      (a:=fE cd.L cd.D) ?_).resolve_left never
    rw [← Ideal.mem_span_singleton,
      ← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=cd.L) (Ideal.span {fE cd.L cd.l})]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [map_mul]
    by_cases hn : aeval z (fE cd.L cd.D) = 0
    · rw [hn,zero_mul]
    have hv := mem_zeroLocus_iff.mp hz _ (Ideal.mem_span_singleton.mpr (dvd_refl _))
    have ez : ![z 0,z 1] = z := by ext i;fin_cases i <;> rfl
    have e (a : AList) : val cd a (z 0,z 1) = aeval z (fE cd.L a) := by
      rw [← extK]
      simp only [ez]
    let u : Y cd := ⟨(z 0,z 1),⟨(e cd.l).trans hv,fun h => hn ((e cd.D).symm.trans h)⟩⟩
    have h := congrFun hp u
    rw [at_point] at h
    change aeval ![z 0,z 1] p = 0 at h
    rw [ez] at h
    rw [h,mul_zero]

abbrev Agrees (x : PF cd) (y : Y cd → cd.L) :=
  Match (generic cd) (points cd) (fE cd.L cd.D) x y

lemma sections (i : Fin cd.n) :
    Agrees cd (cd.sig cd.L cd.fL_irred i) (sectionVal cd i) := by
  refine ⟨1,fE cd.L (cd.r i),?_,?_⟩
  · rw [pow_one]
    exact div_mul_cancel₀ _ (cd.evalC_D_ne_zero cd.L cd.fL_irred)
  · funext u
    rw [pow_one,Pi.mul_apply,points_val,points_val,sectionVal,div_mul_cancel₀ _ u.property.2]

lemma transfer {ι : Type} [Fintype ι] (v : ι → PF cd) (w : ι → Y cd → cd.L)
    (h : ∀ i, Agrees cd (v i) (w i)) :
    finrank cd.L (Submodule.span cd.L (Set.range v)) =
    finrank cd.L (Submodule.span cd.L (Set.range w)) :=
  rank_compare h (same_kernel cd) (gen_inj cd) (pts_inj cd)

lemma section_eq {i : Fin cd.n} {p : Poly cd.L}
    (h : cd.sig cd.L cd.fL_irred i = generic cd p) :
    sectionVal cd i = points cd p := by
  have a := sections cd i
  have b : Agrees cd (generic cd p) (points cd p) :=
    ⟨0,p,by simp⟩
  have c := Match.add a (Match.mul (Match.const (-1)) b)
  have hx := c.zero (same_kernel cd) (gen_inj cd) (pts_inj cd)
  rw [map_neg,map_one,map_neg,map_one,neg_one_mul,neg_one_mul,← sub_eq_add_neg,
    ← sub_eq_add_neg,sub_eq_zero,sub_eq_zero] at hx
  exact hx.mp h

def S := Submodule.span cd.L (insert (1 : Y cd → cd.L)
  (insert (fun u : Y cd => u.val.1)
    (insert (fun u : Y cd => u.val.2) (Set.range (sectionVal cd)))))

lemma simplify_S :
    S cd = Submodule.span cd.L (Set.range (sectionVal cd)) := by
  have a : (1 : Y cd → cd.L) ∈ Set.range (sectionVal cd) :=
    ⟨cd.i0,(section_eq cd (p:=1) (by rw [map_one,cd.sig_i0])).trans (map_one _)⟩
  have b : (fun u : Y cd => u.val.1) ∈ Set.range (sectionVal cd) :=
    ⟨cd.ix,(section_eq cd (p:=X 0) (by rw [generic,aeval_X];exact cd.sig_ix ..)).trans
      (aeval_X _ _)⟩
  have c : (fun u : Y cd => u.val.2) ∈ Set.range (sectionVal cd) :=
    ⟨cd.iy,(section_eq cd (p:=X 1) (by rw [generic,aeval_X];exact cd.sig_iy ..)).trans
      (aeval_X _ _)⟩
  rw [S,Set.insert_eq_of_mem c,Set.insert_eq_of_mem b,Set.insert_eq_of_mem a]

lemma space (k : ℕ) :
    S cd ^ k = Submodule.span cd.L (Set.range
      (fun j : Fin k → Fin cd.n => ∏ i : Fin k, sectionVal cd (j i))) := by
  rw [simplify_S,Submodule.span_pow]
  congr 1
  ext a
  rw [Set.mem_pow_iff_prod]
  constructor
  · rintro ⟨v,hv,rfl⟩
    choose j hj using hv
    exact ⟨j,Finset.prod_congr rfl (fun i _ => hj i)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨fun i => sectionVal cd (j i),fun i => ⟨j i,rfl⟩,rfl⟩

lemma dim_S (k : ℕ) (hk : 1 ≤ k) :
    FiniteDimensional cd.L ↥(S cd ^ k) ∧ finrank cd.L ↥(S cd ^ k) = k*cd.n := by
  rw [space]
  constructor
  · exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  · refine Eq.trans (transfer cd
      (fun j : Fin k → Fin cd.n => ∏ i : Fin k, cd.sig cd.L cd.fL_irred (j i))
      _ ?_).symm (cd.finrank_W cd.L cd.fL_irred k hk)
    intro j
    have a := Match.eval (sections cd) (∏ i : Fin k, X (j i) : MvPolynomial (Fin cd.n) cd.L)
    simp only [map_prod,aeval_X] at a
    exact a


def scalar (j : Fin cd.m) : cd.L :=
  algebraMap cd.F cd.L (algebraMap cd.R cd.F (X j))

def line (j : Fin cd.n → Fin cd.m) (u : Y cd) :=
  ∑ i, scalar cd (j i) * sectionVal cd i u

def xy : Fin 2 → Y cd → cd.L :=
  ![line cd (Fin.castAdd cd.n),line cd (Fin.natAdd cd.n)]

def orig : Fin 2 → PF₀ cd := ![cd.genY,cd.genZ]

abbrev liftMap := planeFuncMapEq cd.fF_irred cd.fL_irred (fE_map cd.l)
def xy' (i : Fin 2) : PF cd := liftMap cd (orig cd i)

lemma line_match (j : Fin cd.n → Fin cd.m) :
    Agrees cd (liftMap cd (∑ i,algebraMap cd.F (PF₀ cd)
      (algebraMap cd.R cd.F (X (j i))) * cd.sig cd.F cd.fF_irred i)) (line cd j) := by
  have a := Match.eval (sections cd)
    (∑ i, C (scalar cd (j i)) * X i : MvPolynomial (Fin cd.n) cd.L)
  simp only [map_sum,map_mul,aeval_C,aeval_X] at a
  have eq : line cd j = ∑ i,algebraMap cd.L (Y cd → cd.L)
      (scalar cd (j i)) * sectionVal cd i := by
    funext u
    rw [line,Finset.sum_apply]
    rfl
  rw [eq]
  unfold liftMap
  simp only [map_sum,map_mul,cd.planeFuncMapEq_sig,cd.planeFuncMapEq_algebraMap_scalar]
  exact a

lemma pair_match (i : Fin 2) : Agrees cd (xy' cd i) (xy cd i) := by
  fin_cases i
  · exact line_match cd (Fin.castAdd cd.n)
  · exact line_match cd (Fin.natAdd cd.n)

lemma line_mem (j : Fin cd.n → Fin cd.m) : line cd j ∈ S cd := by
  have eq : line cd j = ∑ i, scalar cd (j i) • sectionVal cd i := by
    funext u
    rw [line,Finset.sum_apply]
    rfl
  rw [eq,simplify_S]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

def P (k : ℕ) := LinearMap.range (ev (K:=cd.L) (xy cd) k)

lemma inside (k : ℕ) : P cd k ≤ S cd ^ k := by
  rw [P,span_terms,Submodule.span_le]
  rintro _ ⟨w,rfl⟩
  have h : w.val 0 + w.val 1 ≤ k := by rw [← weight];exact w.property
  have a : xy cd 0 ∈ S cd := line_mem cd (Fin.castAdd cd.n)
  have b : xy cd 1 ∈ S cd := line_mem cd (Fin.natAdd cd.n)
  have c : (1 : Y cd → cd.L) ∈ S cd :=
    Submodule.subset_span (Set.mem_insert _ _)
  have t := Submodule.mul_mem_mul
    (Submodule.mul_mem_mul ((S cd).pow_mem_pow a (w.val 0)) ((S cd).pow_mem_pow b (w.val 1)))
    ((S cd).pow_mem_pow c (k-(w.val 0+w.val 1)))
  rw [one_pow,mul_one,← pow_add,← pow_add,Nat.add_sub_of_le h] at t
  simp only [term,Finsupp.prod_pow,Fin.prod_univ_two,SetLike.mem_coe]
  exact t

lemma dim_change (k : ℕ) :
    finrank cd.L (P cd k) =
      finrank cd.F (LinearMap.range (ev (K:=cd.F) (orig cd) k)) := by
  rw [P,span_terms,span_terms]
  have comp := transfer cd
    (fun w : Exp k => term (xy' cd) w.val)
    (fun w : Exp k => term (xy cd) w.val)
    (by
      intro w
      have e := Match.eval (pair_match cd) (monomial w.val 1 : Poly cd.L)
      simp only [aeval_monomial,map_one,one_mul] at e
      exact e)
  rw [← comp]
  have ee (w : Exp k) :
      term (xy' cd) w.val = liftMap cd (term (orig cd) w.val) := by
    simp only [term,Finsupp.prod_pow,xy',map_prod,map_pow]
  rw [show (fun w : Exp k => term (xy' cd) w.val) = (fun w : Exp k => liftMap cd (term (orig cd) w.val)) from funext ee]
  exact finrank_span_map_eq cd.fF_irred cd.fL_irred (fE_map cd.l)
    (fun w : Exp k => term (orig cd) w.val)

lemma rank_formula (k : ℕ) (hk : cd.n ≤ k) :
    finrank cd.L (P cd k) + (k+2-cd.n).choose 2 = (k+2).choose 2 := by
  obtain ⟨g,hg,_,hd,hz,hdvd⟩ := cd.exists_generic_equation
  have ker : ∀ p : Poly cd.F, aeval (orig cd) p = 0 ↔ g ∣ p := by
    intro p
    refine ⟨hdvd p,?_⟩
    rintro ⟨q,rfl⟩
    rw [orig,map_mul,hz,zero_mul]
  have h := hilbert hg.ne_zero ker k (hd.trans_le hk)
  rwa [dim_change,← hd]

lemma degree_ge : 3 ≤ cd.n := by
  obtain ⟨hf,hr⟩ := dim_S cd cd.n cd.n_pos
  have h₁ := Submodule.finrank_mono (inside cd cd.n)
  have h₂ := rank_formula cd cd.n le_rfl
  rw [hr] at h₁
  have hn := cd.n_pos
  by_contra! h
  rcases (by omega : cd.n = 1 ∨ cd.n = 2) with he|he <;>
    rw [he] at h₁ h₂ <;> norm_num [Nat.choose] at h₁ h₂ <;> omega

lemma P_eq (k : ℕ) :
    Submodule.span cd.L {h : Y cd → cd.L | ∃ p : Poly cd.L, p.totalDegree ≤ k ∧
      ∀ u, h u = aeval ![line cd (Fin.castAdd cd.n) u,line cd (Fin.natAdd cd.n) u] p}
    = P cd k := by
  have pt (q : Trunc cd.L k) (u : Y cd) :
      ev (xy cd) k q u =
        aeval ![line cd (Fin.castAdd cd.n) u,line cd (Fin.natAdd cd.n) u] q.val := by
    change aeval (xy cd) q.val u = _
    rw [eval_at]
    congr 1
    ext i
    fin_cases i <;> simp [xy]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro h ⟨p,hp,hv⟩
    let q : Trunc cd.L k := ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
    exact ⟨q,funext fun u => (pt q u).trans (hv u).symm⟩
  · rintro h ⟨q,rfl⟩
    exact Submodule.subset_span ⟨q.val,(mem_restrictTotalDegree _ _ _).mp q.property,pt q⟩
end Curve
end ChartRanks

theorem Conjectures.CenterManuscripts.ModelProjectionHilbertFunction : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let marked := fun l => ∃ v p q, absq v ∧ iso l v p q ∧ ∃ u ∈ Z v, ¬ bad v u; ∀ l, one l → (∃ u, bad l u) → ¬ marked l → let n := (poly l).totalDegree; let A := List (ℤ × ℕ × ℕ); ∀ (D : A) (r : Fin n → A), let V := {u : K × K | ev l u = 0 ∧ ev D u ≠ 0}; let s := fun (i : Fin n) (u : V) => ev (r i) u.val / ev D u.val; (V.Nonempty ∧ (∃ i : Fin n, ∀ u : V, s i u = 1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.1) ∧ (∃ i : Fin n, ∀ u : V, s i u = u.val.2) ∧ ∀ k : ℕ, 1 ≤ k → Module.finrank K (Submodule.span K (Set.range (fun j : Fin k → Fin n => fun u : V => ∏ i : Fin k, s (j i) u))) = k * n) → let m := n + n; let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ g : MvPolynomial (Fin 2) R, ((MvPolynomial.map (algebraMap R F) g).totalDegree = n ∧ ∀ (x : Fin m → ℚ) (u : V), let y := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.castAdd n i))) * s i u; let z := ∑ i : Fin n, (algebraMap ℚ K (x (Fin.natAdd n i))) * s i u; MvPolynomial.aeval ![y,z] (MvPolynomial.map (MvPolynomial.eval x) g) = 0) → let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; let evalL := fun (a : A) (u : L × L) => MvPolynomial.aeval ![u.1,u.2] (poly a); let Y := {u : L × L | evalL l u = 0 ∧ evalL D u ≠ 0}; let t := fun (i : Fin n) (u : L × L) => evalL (r i) u / evalL D u; let c := fun j : Fin m => algebraMap F L (algebraMap R F (MvPolynomial.X j)); let f := fun u : L × L => (∑ i : Fin n, c (Fin.castAdd n i) * t i u, ∑ i : Fin n, c (Fin.natAdd n i) * t i u); let S := Submodule.span L (insert (1 : Y → L) (insert (fun u : Y => u.val.1) (insert (fun u : Y => u.val.2) (Set.range (fun i : Fin n => fun u : Y => t i u.val))))); let P := fun k : ℕ => Submodule.span L {h : Y → L | ∃ p : MvPolynomial (Fin 2) L, p.totalDegree ≤ k ∧ ∀ u : Y, h u = MvPolynomial.aeval ![(f u.val).1,(f u.val).2] p}; ∀ k : ℕ, n ≤ k → FiniteDimensional L ↥(S^k) ∧ Module.finrank L ↥(S^k) = k*n ∧ P k ≤ S^k ∧ Module.finrank L (P k) + (k+2-n).choose 2 = (k+2).choose 2 ∧ 3 ≤ n) := by
  classical
  intro poly _ absq _ K _ one _ _ ev _ _ _ _ l hl _ _ n A D r V s h m R F g _
    T L W evalL Y t c f S P k hk
  let cd : CurveData := ⟨l,D,r,hl.1,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  obtain ⟨hf,hr⟩ := ChartRanks.dim_S cd k (cd.n_pos.trans hk)
  have ep : P k = ChartRanks.P cd k := ChartRanks.P_eq cd k
  rw [ep]
  exact ⟨hf,hr,ChartRanks.inside cd k,ChartRanks.rank_formula cd k hk,ChartRanks.degree_ge cd⟩
