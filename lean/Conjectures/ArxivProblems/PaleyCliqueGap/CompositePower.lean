import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.ComponentRates
import Conjectures.ArxivProblems.PaleyCliqueGap.SignedCurve
import Conjectures.ArxivProblems.PaleyCliqueGap.Pencil
import Conjectures.ArxivProblems.PaleyCliqueGap.Kernels

/-! Closing the last pencil. The signed input comes from the projective
chart. All counts here are on the finite index type of marked points. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits PaleyNeighbors
  PaleyMixed PaleyClass.Pencil Finset

variable {K ι : Type*} [Field K] [Fintype ι]
    {p e d t H₀ H k c : ℕ} {x ε : ι → K}

structure SignedInput (p e d : ℕ) (x ε : ι → K) : Prop where
  hp : 3 ≤ p
  he : 3 ≤ e
  hq : 81 ≤ p^e
  h125 : p^e ≠ 125
  hd : 2*d=p^e+1
  lower : p^e+5 ≤ 2*Fintype.card ι
  extra : p^e % 4=3 → p^e+7 ≤ 2*Fintype.card ι
  upper : 2*Fintype.card ι ≤ p^e+7
  hx : Function.Injective x
  fixed : ∀ i, x i^(p^(e+e)) = x i
  signs : ∀ i, ε i*ε i=1
  identity : ∀ i j, (x i-x j)^d = ε i*ε j*(x i^(p^e)-x j^(p^e))^d
  lines : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^e) → Cap (p^e) T.card

structure Representation (p e d : ℕ) (x ε : ι → K) (A B : I p d → K[X]) : Prop where
  supA : ∀ i, (A i).support ⊆ J p d
  supB : ∀ i, (B i).support ⊆ J p d
  indep : LinearIndependent K A
  left : ∀ i z, (A i).eval (x z) = ε z * (x z^(p^e))^i.val
  slope : ∀ i z, (B i).eval (x z) = x z^(p^e) * (A i).eval (x z)

namespace SignedInput

variable (S : SignedInput p e d x ε)

include S

lemma size : d < Fintype.card ι := by
  have := S.lower
  have := S.hd
  omega

lemma width : Fintype.card ι ≤ (p+1)/2 * p^(e-1) := by
  have he := S.he
  have hp := S.hp
  have hd := S.hd
  have hi := S.upper
  have hq : p*p ≤ p^(e-1) := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hq' : p * p^(e-1) = p^e := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have ht : 2*((p+1)/2) = p+1 := by
    by_contra hh
    have h : 2*(p/2)=p := by omega
    have h' : p^e = 2*(p/2*p^(e-1)) := by rw [← Nat.mul_assoc,h,hq']
    omega
  nlinarith only [congrArg (· * p^(e-1)) ht, hq', hq, hi, hp]

lemma no_agreement (ht : 2*t=p+1) (T : Finset ι) (hT : Fintype.card ι ≤ T.card+t) :
    ¬ HasMobius (fun i : T => x i.val) (p^e) := by
  intro hm
  exact hT.not_gt (line_small S.hp S.he ht S.hq
    (show p^e < 2*Fintype.card ι by have := S.lower; omega) (S.lines T hm))

lemma no_large_five (hp : p=5) (he : 5 ≤ e) (T : Finset ι)
    (hT : Fintype.card ι ≤ T.card+30) :
    ¬ HasMobius (fun i : T => x i.val) (p^e) := by
  subst p
  intro hm
  exact hT.not_gt (line_small_5 he (show 5^e < 2*Fintype.card ι by
    have := S.lower
    omega) (S.lines T hm))

lemma no_global (ht : 2*t=p+1) : ¬ HasMobius x (p^e) := by
  rintro ⟨a,b,c,d,h₁,h₂,h₃⟩
  exact S.no_agreement ht univ (by simp)
    ⟨a,b,c,d,h₁,fun i => h₂ i.val,fun i => h₃ i.val⟩

variable [Fact p.Prime] [CharP K p]

omit [CharP K p] in
lemma theta : 2*((p+1)/2) = p+1 := by
  have hh := twice_half S.hp 1
  rw [pow_one] at hh
  omega

lemma hy : Function.Injective (fun i => x i^(p^e)) :=
  (iterateFrobenius_inj K p e).comp S.hx

lemma represent : ∃ A B : I p d → K[X], Representation p e d x ε A B := by
  obtain ⟨A,B,hA,hB,hl,_,ha,_,hab⟩ := exists_pairs S.hy S.size S.signs S.identity
  exact ⟨A,B,hA,hB,hl,ha,hab⟩

variable {A B : I p d → K[X]} (P : Representation p e d x ε A B)

omit [Fact p.Prime] [CharP K p] in
include P in
lemma marks : Marks (pairs (p^e) A B) x p e d :=
  marks_pairs S.hp (Nat.le_trans (by decide) S.he) S.hd S.hx S.size
    P.supA P.supB P.indep P.slope

include P in
lemma last_budget :
    ∃ H₀, GoodBound ((p+1)/2) (p^(e-1)) (Fintype.card ι)
      (dims (pairs (p^e) A B) p (e-1)) (bound p (e-1)+1) H₀ ∧
      (p^e = 81 → H₀ ≤ 1) ∧ (p^e = 343 → H₀ ≤ 14) := by
  refine aggregate_bound S.hp S.he S.hq S.h125 S.hd S.lower S.extra S.hx S.fixed
    S.identity P.supA P.supB P.left P.slope (S.marks P).ladder ?_
    (S.no_global S.theta) S.no_large_five
  intro he
  subst p
  exact (S.marks P).ternary

lemma line_component {F : K[X][Y]} {s : Finset ι}
    (Cst : Charge p e t (Fintype.card ι) H₀ c) (hF : Irreducible F)
    (hm : ∀ i ∈ s, F.evalEval (x i) (x i^(p^e)) = 0)
    (h1 : xdeg F=1) (h2 : F.natDegree=1) :
    s.card ≤ xdeg F+c*F.natDegree := by
  rw [h1,h2,mul_one,add_comm]
  by_cases hs : 1 < s.card
  · exact Cst.line _ (S.lines s (line_mobius hF h1 h2 S.hy hs hm))
  · omega

variable [IsAlgClosed K]

lemma component {F : K[X][Y]} {s : Finset ι}
    (ht : 2*t=p+1) (Cst : Charge p e t (Fintype.card ι) H₀ c)
    (hF : Irreducible F) (hv : 0 < F.natDegree) (hv' : F.natDegree ≤ t)
    (hm : ∀ i ∈ s, F.evalEval (x i) (x i^(p^e)) = 0)
    (hnum : CurveSizes p e t c (xdeg F) F.natDegree) :
    s.card ≤ xdeg F+c*F.natDegree := by
  have hp := S.hp
  have he := S.he
  have hlt : F.natDegree < p := by omega
  have hlt' := hlt.trans_le (Nat.le_self_pow (show e≠0 by omega) p)
  refine PaleyCurve.Signed.component_bound (u := xdeg F) hF rfl rfl hv hlt hlt'
    S.hx S.fixed S.hd S.signs S.identity hm ?_ (S.line_component Cst hF hm) ?_
  · rcases hnum with ⟨hu,hc,_⟩ | ⟨hu,hv,rfl,_⟩ | ⟨h,_⟩
    · exact PaleyCurve.Signed.noninvariant_generic hu hv' hc
    · exact PaleyCurve.Signed.noninvariant343 hu hv
    · exact h
  · rcases hnum with ⟨_,hc,hs⟩ | ⟨_,hv,rfl,hq⟩ | ⟨_,h⟩
    · exact PaleyCurve.Signed.width_generic hv' hc hs S.hd
    · rw [hq]
      exact PaleyCurve.Signed.width343 hv
    · intro M heq hge
      exact (h heq).not_ge hge |>.elim

include P in
lemma factor [DecidableEq K] {r : ℕ} {R : Fin r → K[X][Y]}
    (ht : 2*t=p+1) (Cst : Charge p e t (Fintype.card ι) H₀ c)
    (hspan : Submodule.span K[X] (Set.range R) = rowModule (stage (pairs (p^e) A B) p (e-1)))
    (hk : k ≤ 1) (hh : H ≤ H₀+(bound p (e-1)+1)*k) (hH : H < p^(e-1))
    (F : K[X][Y]) (hF : Irreducible F) (hu : 0 < xdeg F) (hv : 0 < F.natDegree)
    (hv' : F.natDegree ≤ t-k)
    (hker : shortKernel (fun i => (pack p t (R i)).1) (fun i => (pack p t (R i)).2) H F) :
    (univ.filter (fun i => F.evalEval (x i) (x i^(p^e)) = 0)).card ≤
      xdeg F + c*F.natDegree := by
  let s := univ.filter (fun i => F.evalEval (x i) (x i^(p^e)) = 0)
  have hmark : ∀ i ∈ s, F.evalEval (x i) (x i^(p^e)) = 0 :=
    fun _ hi => (mem_filter.mp hi).2
  have he := S.he
  have hs := S.lower
  have hq := S.hq
  have htop := S.upper
  by_cases hder : derivative (swap F) = 0
  · exact last_inseparable S.hp (by omega) ht S.hd S.hx S.size (by omega) S.fixed
      S.identity P.supA P.supB P.left P.slope Cst.low Cst.mixed
      (second_size S.hp S.he ht (by omega)) (S.no_agreement ht)
      hF hu hv (by omega) hder hmark
  obtain ⟨h,hnz,hx,hy,hdv⟩ := hker
  apply S.component ht Cst hF hv (by omega) hmark
  let u := fun i => x i^(p^(e-1))
  have huinj : Function.Injective u := (iterateFrobenius_inj K p (e-1)).comp S.hx
  refine Cst.kernel _ _ _ _ hk hv hv' hh hH ?_
  refine PaleyCurve.Fibre.kernelEstimate K ι p S.hp ht S.hx huinj hF hu hv hder
    hnz hx (fun j => Nat.le_sub_one_of_lt (hy j)) ?_
  exact last_off_center (h := h) (R := R) S.hp (by omega) ht S.hd S.hx S.size
    S.identity P.supA P.supB P.left P.slope hspan hdv

include P in
lemma contradiction
    (G : GoodBound ((p+1)/2) (p^(e-1)) (Fintype.card ι)
      (dims (pairs (p^e) A B) p (e-1)) (bound p (e-1)+1) H₀)
    (Cst : Charge p e ((p+1)/2) (Fintype.card ι) H₀ c) : False := by
  classical
  have M := S.marks P
  have hw := S.width
  have hθ := S.theta
  have ht : 0 < (p+1)/2 := by have := G.theta; omega
  obtain ⟨hr,hr'⟩ := M.rank_range hw G
  rcases hr.eq_or_lt with h|h
  · obtain ⟨R,hspan,hh,L⟩ := M.last_rows hw G h.symm
    have h0 := G.zero_height hh
    have hstrict : (∑ i, xdeg (R i)) < p^(e-1) :=
      h0.trans_lt ((Nat.le_add_right _ _).trans_lt G.strict)
    have hcard := PaleyClass.pencil₀ Cst.pos ht S.hx S.hy L.total L.left L.right
      L.columns L.rows L.marked
      (S.factor P (k := 0) hθ Cst hspan (by decide) (by simpa using h0) hstrict)
    exact Cst.total.not_ge (hcard.trans (Nat.add_le_add_right h0 _))
  · have hr1 := Nat.le_antisymm hr' h
    obtain ⟨R,hspan,hh,L⟩ := M.last_rows hw G hr1
    obtain ⟨hsmall,hstrict⟩ := G.one_height hh
    have h1 : (∑ i, xdeg (R i)) ≤ H₀+(bound p (e-1)+1)*1 := by
      have := G.count
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    have hcard := PaleyClass.pencil₁ Cst.pos ht S.hx S.hy L.total L.left L.right
      L.columns L.rows L.marked
      (S.factor P (k := 1) hθ Cst hspan le_rfl h1 hstrict)
    exact (max_lt hsmall ((Nat.le_add_left _ _).trans_lt Cst.total)).not_ge hcard

end SignedInput

/-- Prime powers of exponent at least three, beyond the two small exceptions
27 and 125. All bounds are consequences of the signed chart and the cap. -/
theorem composite [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hp : 3 ≤ p) (he : 3 ≤ e) (hq : 81 ≤ p^e) (h125 : p^e ≠ 125)
    (hd : 2*d=p^e+1) (hN : p^e+5 ≤ 2*Fintype.card ι)
    (hN' : p^e % 4=3 → p^e+7 ≤ 2*Fintype.card ι)
    (hmax : 2*Fintype.card ι ≤ p^e+7) (hx : Function.Injective x)
    (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hε : ∀ i, ε i*ε i=1)
    (hxy : ∀ i j, (x i-x j)^d = ε i*ε j*(x i^(p^e)-x j^(p^e))^d)
    (hcap : ∀ T : Finset ι, HasMobius (fun i : T => x i.val) (p^e) → Cap (p^e) T.card) :
    False := by
  have S : SignedInput p e d x ε :=
    ⟨hp,he,hq,h125,hd,hN,hN',hmax,hx,hfix,hε,hxy,hcap⟩
  obtain ⟨A,B,P⟩ := S.represent
  obtain ⟨H₀,G,h81,h343⟩ := S.last_budget P
  obtain ⟨c,Cst⟩ := choose_charge hp (Fact.out : p.Prime) he S.theta hq h125 hN hN'
    G.small h81 h343
  exact S.contradiction P G Cst

end PaleyShift
