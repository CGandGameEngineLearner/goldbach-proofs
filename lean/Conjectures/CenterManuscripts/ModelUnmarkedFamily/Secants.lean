import Mathlib
import Conjectures.CenterManuscripts.ModelOrderedPairOrbit

/- SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
namespace Unmarked
open MvPolynomial

variable {K L I : Type} [Field K] [Field L] [Algebra K L]

lemma constant [IsAlgClosed K] {x : L} (h : IsAlgebraic K x) :
    ∃ a : K, algebraMap K L a = x := by
  change x ∈ Set.range (algebraMap K L)
  simpa only [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure K L), IntermediateField.mem_bot] using mem_algebraicClosure_iff.mpr h

lemma avoid [Infinite K] {d : MvPolynomial I K} (hd : d ≠ 0) :
    ∃ a : I → K, eval a d ≠ 0 := by
  exact not_forall.mp (fun h => hd (MvPolynomial.funext fun a => (h a).trans (map_zero _).symm))

def line (a b : I → K) (i : I) : Polynomial K :=
  Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)

lemma onLine (a b : I → K) (p : MvPolynomial I K) :
    (aeval (line a b) p).eval 0 = eval a p ∧ (aeval (line a b) p).eval 1 = eval b p := by
  induction p using MvPolynomial.induction_on <;> simp_all [line]

/- Start at a point a where both denominators survive. Choose b where the
   numerator of x minus x(a) times the denominator is nonzero. Even if b
   is a pole, a constant restriction would contradict this last choice. -/
lemma restrictLine [Infinite K] [IsAlgClosed K] (c : I → L) (hc : AlgebraicIndependent K c)
    (A B : K) (x y : L) (hx : Transcendental K x)
    (ex : x ∈ IntermediateField.adjoin K (Set.range c))
    (ey : y ∈ IntermediateField.adjoin K (Set.range c))
    (he : y^2 = x^3 + algebraMap K L A * x + algebraMap K L B) :
    ∃ u v : RatFunc K, Transcendental K u ∧
      v^2 = u^3 + algebraMap K (RatFunc K) A * u + algebraMap K (RatFunc K) B := by
  obtain ⟨r,s,hr⟩ := (IntermediateField.mem_adjoin_range_iff K c x).mp ex
  obtain ⟨t,w,ht⟩ := (IntermediateField.mem_adjoin_range_iff K c y).mp ey
  have hs : aeval c s ≠ 0 := fun h => hx (by rw [hr,h,div_zero]; exact isAlgebraic_zero)
  have hy : y ≠ 0 := by
    intro h
    apply hx
    refine ⟨Polynomial.X^3 + Polynomial.C A * Polynomial.X + Polynomial.C B, ?_, ?_⟩
    · intro eq
      simpa using congrArg (fun p : Polynomial K => p.coeff 3) eq
    · simpa [h] using he.symm
  have hw : aeval c w ≠ 0 := fun h => hy (by rw [ht,h,div_zero])
  have hd : s * w ≠ 0 := fun h => mul_ne_zero hs hw (by rw [← map_mul,h,map_zero])
  obtain ⟨a,ha⟩ := avoid hd
  let k := eval a r / eval a s
  have hk : r - C k * s ≠ 0 := by
    intro h
    apply hx
    rw [hr,sub_eq_zero.mp h,map_mul,aeval_C,mul_div_cancel_right₀ _ hs]
    exact isAlgebraic_algebraMap _
  obtain ⟨b,hb⟩ := avoid hk
  have hpoly : t^2 * s^3 = (r^3 + C A * r * s^2 + C B * s^3) * w^2 := by
    apply algebraicIndependent_iff_injective_aeval.mp hc
    simp only [map_pow,map_mul,map_add,aeval_C]
    rw [hr,ht] at he
    field_simp at he
    linear_combination he
  let f : MvPolynomial I K →ₐ[K] RatFunc K :=
    (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)).comp (aeval (line a b))
  have lift (p q : MvPolynomial I K) (h : f p = f q) :
      eval a p = eval a q ∧ eval b p = eval b q := by
    have h' : aeval (line a b) p = aeval (line a b) q := RatFunc.algebraMap_injective K h
    rw [← (onLine a b p).1, ← (onLine a b p).2, h']
    exact onLine a b q
  have nz : f s * f w ≠ 0 := by
    rw [← map_mul, ← map_zero f]
    exact fun h => ha ((lift _ _ h).1.trans (map_zero _))
  obtain ⟨es,ew⟩ := mul_ne_zero_iff.mp nz
  refine ⟨f r / f s, f t / f w, ?_, ?_⟩
  · intro h
    obtain ⟨v,hv⟩ := constant h
    have h' : f r = f (C v * s) := by
      rw [map_mul,show f (C v) = algebraMap K (RatFunc K) v from f.commutes v]
      exact (div_eq_iff es).mp hv.symm
    obtain ⟨ea,eb⟩ := lift _ _ h'
    simp only [map_mul,eval_C] at ea eb
    rw [map_mul] at ha
    have ea' := (mul_ne_zero_iff.mp ha).1
    have ev : k = v := (div_eq_iff ea').mpr ea
    exact hb (by rw [map_sub,map_mul,eval_C,ev,eb,sub_self])
  · have h := congrArg f hpoly
    simp only [map_pow,map_mul,map_add] at h
    have fC (d : K) : f (C d) = algebraMap K (RatFunc K) d := f.commutes d
    rw [fC, fC] at h
    field_simp
    linear_combination h

open Cardinal CM013

variable {n : ℕ}

def ClosedSq (U : IntermediateField K L) : Prop := ∀ x : L, x^2 ∈ U → x ∈ U

lemma count {J : Type} (c : I → L) (hi : AlgebraicIndependent K c) (d : J → L)
    (h : ∀ U : IntermediateField K L, ClosedSq U → (∀ j, d j ∈ U) → ∀ i, c i ∈ U) :
    Cardinal.mk I ≤ Cardinal.mk J := by
  let f : MvPolynomial J K →ₐ[K] L := aeval d
  let S := f.range
  let U : IntermediateField K L :=
    { (Subalgebra.algebraicClosure S L).restrictScalars K with
      inv_mem' := fun _ ha => IsAlgebraic.inv ha }
  have hu : ClosedSq U := fun _ hx => IsAlgebraic.of_pow (n := 2) (by decide) hx
  have hd (j) : d j ∈ U :=
    isAlgebraic_algebraMap (R := S) ⟨_, X j, aeval_X d j⟩
  have le := (lower S hi (h U hu hd)).trans
    (trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  simpa only [trdeg_of_isDomain, lift_id] using le

def Killed (c : Fin (n+n) → L) (v : Fin n → L) : Prop :=
  ∀ b, ∑ i, c (row b i) * v i = 0

lemma solveRow (U : IntermediateField K L) {c : Fin (n+n) → L} {v : Fin n → L}
    (hv : Killed c v) (j : Fin n) (hj : v j ≠ 0) (hm : ∀ i, v i ∈ U)
    (hc : ∀ b i, i ≠ j → v i ≠ 0 → c (row b i) ∈ U) (b : Bool) : c (row b j) ∈ U := by
    have h := (Finset.add_sum_erase Finset.univ (fun k => c (row b k) * v k)
      (Finset.mem_univ j)).trans (hv b)
    rw [eq_div_iff hj |>.mpr (eq_neg_of_add_eq_zero_left h)]
    exact U.div_mem (U.neg_mem (U.sum_mem fun k hk => by
      by_cases h : v k = 0
      · simp [h]
      exact U.mul_mem (hc b k (Finset.mem_erase.mp hk).1 h) (hm k))) (hm j)

lemma solveAll (U : IntermediateField K L) {c : Fin (n+n) → L} {v : Fin n → L}
    (hv : Killed c v) (j : Fin n) (hj : v j ≠ 0) (hm : ∀ i, v i ∈ U)
    (hc : ∀ b i, i ≠ j → c (row b i) ∈ U) : ∀ i, c i ∈ U := by
  refine rows _ fun b i => ?_
  by_cases hij : i = j
  · exact hij.symm ▸ solveRow U hv j hj hm (fun a k e _ => hc a k e) b
  exact hc b i hij

lemma independentPair {c : Fin (n+n) → L} (hi : AlgebraicIndependent K c)
    {v : Fin n → L} (hv : Killed c v) (hne : ∃ j, v j ≠ 0) (x : L)
    (h : ∀ U : IntermediateField K L, ClosedSq U → x ∈ U → ∀ i, v i ∈ U) : False := by
  obtain ⟨j,hj⟩ := hne
  let d : Unit ⊕ Ix j → L := Sum.elim (fun _ => x) (fun z => c (row z.1 z.2.val))
  have le := count c hi d fun U hU hd =>
    solveAll U hv j hj (h U hU (hd (.inl ()))) (fun b i he => hd (.inr (b,⟨i,he⟩)))
  have e : 2 + Cardinal.mk (Ix j) ≤ 1 + Cardinal.mk (Ix j) := by
    rw [size]
    simpa only [mk_sum, mk_unit, lift_id] using le
  rw [mk_fintype] at e
  have : 2 + Fintype.card (Ix j) ≤ 1 + Fintype.card (Ix j) := by exact_mod_cast e
  omega

lemma detKilled {c : Fin (n+n) → L} {v w : Fin n → L} (hv : Killed c v) (hw : Killed c w)
    (k : Fin n) : Killed c (fun i => v i * w k - w i * v k) := by
  intro b
  simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, hv b, hw b,
    zero_mul, sub_self]

/- A nonzero minor would let us recover two coefficients in each of the
   two projection rows. The three abscissas and the other 2n − 4 entries
   cannot account for 2n algebraically independent coefficients. -/
lemma collinear {c : Fin (n+n) → L} (hi : AlgebraicIndependent K c)
    {v w : Fin n → L} (hv : Killed c v) (hw : Killed c w) (hne : ∃ j, v j ≠ 0)
    (x y z : L) (h : ∀ U : IntermediateField K L, ClosedSq U → x ∈ U → y ∈ U → z ∈ U →
      ∀ i, v i ∈ U ∧ w i ∈ U) :
    ∃ t : L, ∀ i, w i = t * v i := by
  obtain ⟨j,hj⟩ := hne
  refine ⟨w j / v j, fun k => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  by_contra ne
  have nk : k ≠ j := by rintro rfl; exact ne rfl
  let S := (Finset.univ.erase j).erase k
  let d : Fin 3 ⊕ (Bool × ↥S) → L :=
    Sum.elim ![x,y,z] (fun a => c (row a.1 a.2.val))
  have le := count c hi d (by
    intro U hU hd
    have mem := h U hU (hd (.inl 0)) (hd (.inl 1)) (hd (.inl 2))
    have free (b : Bool) (i : Fin n) (ij : i ≠ j) (ik : i ≠ k) : c (row b i) ∈ U :=
      hd (.inr (b, ⟨i, by simp [S,ij,ik]⟩))
    have aux := solveRow U (detKilled hv hw j) k
      (sub_ne_zero.mpr (by rw [mul_comm (v k)]; exact Ne.symm ne))
      (fun i => U.sub_mem (U.mul_mem (mem i).1 (mem j).2) (U.mul_mem (mem i).2 (mem j).1))
    apply solveAll U hv j hj (fun i => (mem i).1)
    intro b i ij
    by_cases ik : i = k
    · subst i
      refine aux (fun a r rk hn => free a r ?_ rk) b
      rintro rfl
      exact hn (by ring)
    exact free b i ij ik)
  have sc : Fintype.card ↥S = n-2 := by
    rw [Fintype.card_coe]
    unfold S
    rw [Finset.card_erase_of_mem (by simp [nk]), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    omega
  simp only [mk_fintype,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_bool,sc,Nat.cast_le] at le
  have := j.isLt
  have := k.isLt
  omega

variable {M : Type} [Field M] [Algebra K M]

lemma interpolate {D : Type} [AddCommGroup D] [Module K D] {f : I → D}
    (h : LinearIndependent K f) (g : I → K) : ∃ u : D →ₗ[K] K, ∀ i, u (f i) = g i := by
  obtain ⟨u,hu⟩ := ((Module.Basis.span h).constr K g).exists_extend
  refine ⟨u,fun i => ?_⟩
  have e := DFunLike.congr_fun hu (Module.Basis.span h i)
  rw [Module.Basis.constr_basis, Module.Basis.span_apply] at e
  exact e

lemma symmetric [CharZero K] {v : Fin n × Fin n → L} (hv : LinearIndependent K v)
    (e : Sym2 (Fin n) → Fin n × Fin n) (he : ∀ i, s((e i).1,(e i).2) = i) :
    LinearIndependent K (fun i => v (e i) + v (e i).swap) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  obtain ⟨u,hu⟩ := interpolate hv (fun p => if s(p.1,p.2) = j then 1 else 0)
  have eq (i) : u (v (e i) + v (e i).swap) = if i = j then 2 else 0 := by
    rw [map_add,hu,hu,Prod.fst_swap,Prod.snd_swap,he,Sym2.eq_swap,he]
    split <;> norm_num
  have h := congrArg u hg
  simp only [map_sum,map_smul,eq,map_zero,smul_eq_mul] at h
  simpa using h

/- On a secant, subtract the two square terms from evaluation at r.
   Dividing by t(1 − t) recovers the symmetric mixed products. Their
   independence forces n(n + 1)/2 independent vectors in dimension 2n. -/
lemma noThird [CharZero K] (hn : 4 ≤ n) (sct : Fin n → M)
    (W : Submodule K M) [FiniteDimensional K W] (hW : Module.finrank K W = 2*n)
    (hw : ∀ i j, sct i * sct j ∈ W)
    (p q r : M →ₐ[K] L)
    (hli : LinearIndependent K (fun ij : Fin n × Fin n => p (sct ij.1) * q (sct ij.2)))
    (t : L) (ht : ∀ i, r (sct i) - p (sct i) = t * (q (sct i) - p (sct i))) :
    t = 0 ∨ t = 1 := by
  classical
  by_contra! h
  have hnz : t * (1-t) ≠ 0 := mul_ne_zero h.1 (sub_ne_zero.mpr (Ne.symm h.2))
  let u : M →ₗ[K] L := (t * (1-t))⁻¹ •
    (r.toLinearMap - (1-t)^2 • p.toLinearMap - t^2 • q.toLinearMap)
  choose e he using (Sym2.mk_surjective (α := Fin n))
  let b : Sym2 (Fin n) → W := fun i => ⟨_, hw (e i).1 (e i).2⟩
  have heq : (u.comp W.subtype) ∘ b = (fun i =>
      p (sct (e i).1) * q (sct (e i).2) + p (sct (e i).2) * q (sct (e i).1)) := by
    funext i
    simp only [Function.comp_apply, LinearMap.comp_apply, b, Submodule.subtype_apply, u,
      LinearMap.smul_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_mul, smul_eq_mul]
    rw [eq_add_of_sub_eq (ht (e i).1),eq_add_of_sub_eq (ht (e i).2),inv_mul_eq_div, div_eq_iff hnz]
    ring
  have hb : LinearIndependent K b := by
    apply LinearIndependent.of_comp (u.comp W.subtype)
    rw [heq]
    exact symmetric hli e he
  have le := hb.fintype_card_le_finrank
  rw [hW] at le
  have hc := Sym2.two_mul_cardinalMk_sym2 (Fin n)
  rw [mk_fintype,mk_fintype,Fintype.card_fin] at hc
  have eq : 2 * Fintype.card (Sym2 (Fin n)) = n * (n+1) := by exact_mod_cast hc
  nlinarith

structure Model (K M : Type) [Field K] [Field M] [Algebra K M] (n : ℕ) where
  A : K
  B : K
  x : M
  y : M
  sec : Fin n → M
  tr : Transcendental K x
  rel : y^2 = x^3 + algebraMap K M A * x + algebraMap K M B
  gen : ∀ U : IntermediateField K M, x ∈ U → y ∈ U → U = ⊤
  sep : IntermediateField.adjoin K (Set.range sec) = ⊤
  dim : ∃ W : Submodule K M, FiniteDimensional K W ∧ Module.finrank K W = 2*n ∧
    ∀ i j, sec i * sec j ∈ W
  large : 4 ≤ n

namespace Model
variable (D : Model K M n)

def proj (c : Fin (n+n) → L) (p : M →ₐ[K] L) (b : Bool) :=
  ∑ i, c (row b i) * p (D.sec i)

lemma cubic (p : M →ₐ[K] L) :
    p D.y ^ 2 = p D.x ^ 3 + algebraMap K L D.A * p D.x + algebraMap K L D.B := by
  simpa only [map_add,map_pow,map_mul,AlgHom.commutes] using congrArg p D.rel

lemma coord (U : IntermediateField K L) (hU : ClosedSq U)
    (p : M →ₐ[K] L) (hx : p D.x ∈ U) (z : M) : p z ∈ U := by
  have hy : p D.y ∈ U := hU _ (by
    rw [D.cubic p]
    exact U.add_mem (U.add_mem (pow_mem hx 3) (U.mul_mem (U.algebraMap_mem _) hx))
      (U.algebraMap_mem _))
  change z ∈ U.comap p
  rw [D.gen (U.comap p) hx hy]
  trivial

lemma ext {p q : M →ₐ[K] L} (h : ∀ i, p (D.sec i) = q (D.sec i)) : p = q := by
  apply DFunLike.ext
  intro z
  obtain ⟨r,s,e⟩ := (IntermediateField.mem_adjoin_range_iff K D.sec z).mp
    (D.sep.symm ▸ (show z ∈ (⊤ : IntermediateField K M) from trivial))
  rw [e,map_div₀,map_div₀,comp_aeval_apply,comp_aeval_apply,comp_aeval_apply,comp_aeval_apply]
  simp_rw [h]

lemma diff {c : Fin (n+n) → L} {p q : M →ₐ[K] L} (h : D.proj c q = D.proj c p) :
    Killed c (fun i => q (D.sec i) - p (D.sec i)) := by
  intro b
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun h b)

lemma apart {p q : M →ₐ[K] L} (hne : q ≠ p) :
    ∃ i, q (D.sec i) - p (D.sec i) ≠ 0 := by
  by_contra! h
  exact hne (D.ext fun i => sub_eq_zero.mp (h i))

lemma two [CharZero K] {c : Fin (n+n) → L} (hi : AlgebraicIndependent K c)
    (p q : M →ₐ[K] L) (hne : q ≠ p) (he : D.proj c q = D.proj c p)
    (hli : LinearIndependent K (fun ij : Fin n × Fin n => p (D.sec ij.1) * q (D.sec ij.2)))
    (r : M →ₐ[K] L) (hr : D.proj c r = D.proj c p) : r = p ∨ r = q := by
  obtain ⟨t,ht⟩ := collinear hi (D.diff he) (D.diff hr) (D.apart hne)
    (p D.x) (q D.x) (r D.x) fun U hU a b d i =>
      ⟨U.sub_mem (D.coord U hU q b _) (D.coord U hU p a _),
       U.sub_mem (D.coord U hU r d _) (D.coord U hU p a _)⟩
  obtain ⟨W,hfin,hW,hw⟩ := D.dim
  rcases noThird D.large D.sec W hW hw p q r hli t ht with e|e
  · exact Or.inl (D.ext fun i => sub_eq_zero.mp (by simpa only [e,zero_mul] using ht i))
  · exact Or.inr (D.ext fun i => sub_left_inj.mp (by simpa only [e,one_mul] using ht i))

end Model

lemma chord {a b x y u v m : L} (hp : y^2 = x^3 + a*x + b)
    (hq : v^2 = u^3 + a*u + b) (hne : u ≠ x) (hm : m * (u-x) = v-y) :
    let z := m^2-x-u
    (y + m * (z-x))^2 = z^3 + a*z + b := by
  have h : m * (v+y) = u^2 + u*x + x^2 + a := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination (v+y) * hm + hq - hp
  have h' : 2*m*y + m^2 * (u-x) = u^2 + u*x + x^2 + a := by
    linear_combination h + m * hm
  intro z
  have e : z = m^2-x-u := rfl
  have h'' : 2*m*y + m^2*(z-x) = z^2 + z*x + x^2 + a := by
    linear_combination h' - (z-u)*e
  linear_combination hp + (z-x)*h''

lemma chordFixed {x y u v : L} (m z w : L)
    (hm : m = (v-y)/(u-x)) (hz : z = m^2-x-u) (hw : w = y + m*(z-x))
    (hne : u ≠ x) {E : Type} [Field E] [Algebra E L] (σ : L ≃ₐ[E] L)
    (h : (σ x = x ∧ σ y = y ∧ σ u = u ∧ σ v = v) ∨
      (σ x = u ∧ σ y = v ∧ σ u = x ∧ σ v = y)) :
    σ z = z ∧ σ w = w := by
  rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · simp only [hw,hz,hm,map_div₀,map_add,map_sub,map_pow,map_mul,a,b,c,d,and_self]
  have e : σ m = m := by
    rw [hm,map_div₀,map_sub,map_sub,a,b,c,d,← neg_sub v,← neg_sub u,neg_div_neg_eq]
  have f : σ z = z := by rw [hz,map_sub,map_sub,map_pow,e,a,c]; ring
  refine ⟨f, ?_⟩
  rw [hw,map_add,map_mul,map_sub,f,b,e,a]
  linear_combination -((eq_div_iff (sub_ne_zero.mpr hne)).mp hm)

namespace Model
variable (D : Model K M n)

lemma notConstant {c : Fin (n+n) → L} (hi : AlgebraicIndependent K c)
    (p q : M →ₐ[K] L) (hne : q ≠ p) (he : D.proj c q = D.proj c p)
    (h : ∀ U : IntermediateField K L, ClosedSq U → p D.x ∈ U → q D.x ∈ U) : False := by
  exact independentPair hi (D.diff he) (D.apart hne) (p D.x)
    fun U hU a i => U.sub_mem (D.coord U hU q (h U hU a) _) (D.coord U hU p a _)

/- The chord meets the cubic again at (z,w). If z were constant, one
   branch would determine the other up to algebraic extension, violating
   the parameter count. The two branches are permuted by Galois, so the
   third intersection descends and can be restricted to a line. -/
lemma descent [CharZero K] [IsAlgClosed K] {c : Fin (n+n) → L} (hi : AlgebraicIndependent K c)
    (p q : M →ₐ[K] L) (hne : q ≠ p) (he : D.proj c q = D.proj c p)
    (hli : LinearIndependent K (fun ij : Fin n × Fin n => p (D.sec ij.1) * q (D.sec ij.2)))
    [IsGalois (IntermediateField.adjoin K (Set.range c)) L]
    (hfix : ∀ b, D.proj c p b ∈ IntermediateField.adjoin K (Set.range c)) :
    ∃ u v : RatFunc K, Transcendental K u ∧
      v^2 = u^3 + algebraMap K (RatFunc K) D.A * u + algebraMap K (RatFunc K) D.B := by
  let E := IntermediateField.adjoin K (Set.range c)
  have hne' : q D.x ≠ p D.x :=
    fun h => D.notConstant hi p q hne he fun _ _ hx => h.symm ▸ hx
  let m := (q D.y - p D.y) / (q D.x - p D.x)
  let z := m^2 - p D.x - q D.x
  let w := p D.y + m*(z-p D.x)
  have hw : w^2 = z^3 + algebraMap K L D.A * z + algebraMap K L D.B :=
    chord (D.cubic p) (D.cubic q) hne' (div_mul_cancel₀ _ (sub_ne_zero.mpr hne'))
  have hz : Transcendental K z := by
    intro h
    obtain ⟨a,ha⟩ := constant h
    apply D.notConstant hi p q hne he
    intro U hU hx
    have az : z ∈ U := ha ▸ U.algebraMap_mem a
    have aw : w ∈ U := hU _ (hw.symm ▸ U.add_mem
      (U.add_mem (pow_mem az 3) (U.mul_mem (U.algebraMap_mem _) az)) (U.algebraMap_mem _))
    have nz : z ≠ p D.x := by
      intro e
      have ep : p (algebraMap K M a) = p D.x := by rw [p.commutes,ha,e]
      exact D.tr ((p.injective ep) ▸ isAlgebraic_algebraMap a)
    have am : m ∈ U := by
      have em : m = (w - p D.y)/(z-p D.x) := (eq_div_iff (sub_ne_zero.mpr nz)).mpr
        (by dsimp [w]; ring)
      rw [em]
      exact U.div_mem (U.sub_mem aw (D.coord U hU p hx _)) (U.sub_mem az hx)
    have eq : q D.x = m^2 - p D.x - z := by unfold z; ring
    rw [eq]
    exact U.sub_mem (U.sub_mem (pow_mem am 2) hx) az
  have fixed (σ : L ≃ₐ[E] L) : σ z = z ∧ σ w = w := by
    let f := σ.toAlgHom.restrictScalars K
    have stay {x : L} (hx : x ∈ E) : σ x = x := σ.commutes ⟨x,hx⟩
    have either (r : M →ₐ[K] L) (hr : D.proj c r = D.proj c p) :
        f.comp r = p ∨ f.comp r = q := by
      apply D.two hi p q hne he hli
      funext b
      have a : σ (D.proj c r b) = D.proj c p b := by rw [hr]; exact stay (hfix b)
      unfold proj at a
      rw [map_sum] at a
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) a
      rw [map_mul,stay (IntermediateField.subset_adjoin K _ (Set.mem_range_self (row b i)))]
      rfl
    apply chordFixed m z w rfl rfl rfl hne' σ
    have neq : f.comp p ≠ f.comp q := fun ee => hne (DFunLike.ext _ _ fun i =>
      f.injective (DFunLike.congr_fun ee.symm i))
    rcases either p rfl with a|a <;> rcases either q he with b|b
    · exact (neq (a.trans b.symm)).elim
    · exact .inl ⟨DFunLike.congr_fun a _,DFunLike.congr_fun a _,
        DFunLike.congr_fun b _,DFunLike.congr_fun b _⟩
    · exact .inr ⟨DFunLike.congr_fun a _,DFunLike.congr_fun a _,
        DFunLike.congr_fun b _,DFunLike.congr_fun b _⟩
    · exact (neq (a.trans b.symm)).elim
  have mem (x : L) (h : ∀ σ : L ≃ₐ[E] L, σ x = x) : x ∈ E := by
    obtain ⟨r,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) x).mpr h
    exact r.property
  exact restrictLine c hi D.A D.B z w hz (mem z fun σ => (fixed σ).1)
    (mem w fun σ => (fixed σ).2) hw

end Model
end Unmarked

