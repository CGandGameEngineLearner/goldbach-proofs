import Mathlib
import Conjectures.CenterManuscripts.FieldBoundedRootTable

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
   and Finitely Generated Subrings, §7 (53bd725dcc), subrings.tex.
   L-center-manuscripts-subring-integral-multiplier.
   We use RootC's integer annihilator search and trace and determinant
   estimates from the verified goldbach.tech module FieldBoundedRootTable
   (SHA-256 f9680ae347752197cd8ac4d7cda873180e6a1adaba831d7121cc49bab32cd87b),
   and FieldSysCommon from its dependency FieldSystemVerification
   (SHA-256 4e7121ad56a626cf98f3a21dd58638dbed699a824dd52a02739c35695ef2ff2a).
   Our expression compiler is adapted from our earlier SubringExpressionRecovery,
   originally using @wuumark's FieldSystemWitness (sub_a9bb17a58edb92226609f3f407965e60).
   We search for a multiple of a single generator and bound the discriminant
   of a scaled integral generator, without assuming that its powers give an
   integral basis. -/

namespace UniformMultiple
open FieldSysCommon
open scoped Classical

def capBound (D B : ℕ) : ℕ :=
  RootC.cap D (D * ((B+1)^D * (B+1)^D))

def radius (m : ℕ) (w : List ℤ) : ℕ :=
  m * ((RootC.size w + 1) * (RootC.size w + 1))

section Arithmetic
open Primrec

theorem capBoundP : Primrec₂ capBound := by
  have p : Primrec (fun u : ℕ × ℕ => (u.2 + 1) ^ u.1) :=
    RootC.powP.comp (succ.comp snd) fst
  exact (nat_mul.comp (RootC.powP.comp fst fst)
    (RootC.powP.comp (succ.comp (nat_mul.comp fst (nat_mul.comp p p))) fst)).to₂

theorem radiusP : Primrec₂ radius := by
  have s : Primrec (fun u : ℕ × List ℤ => RootC.size u.2 + 1) :=
    succ.comp (RootC.sizeP.comp snd)
  exact (nat_mul.comp fst (nat_mul.comp s s)).to₂

theorem factorialP : Primrec Nat.factorial := by
  have step : Primrec₂ (fun _ : ℕ => fun w : ℕ × ℕ => (w.1+1)*w.2) :=
    (nat_mul.comp (succ.comp (fst.comp snd)) (snd.comp snd)).to₂
  refine ((Primrec.nat_rec (const 1) step).comp Primrec.id Primrec.id).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.factorial_succ]
    exact congrArg ((n+1) * ·) ih

end Arithmetic

section Theory
variable {K : Type} [Field K] [NumberField K]

theorem multiple_mem (S : Set K) (a : K) (ha : a ∈ Algebra.adjoin ℚ S) :
    ∃ m : ℕ, 0 < m ∧ (m : K) * a ∈ Algebra.adjoin ℤ S := by
  let R := Algebra.adjoin ℤ S
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1,by decide, by simpa using (Algebra.subset_adjoin hx : x ∈ R)⟩
  | algebraMap q =>
    have e : (q.den : ℚ) * q = q.num := by
      calc
        _ = (q.den : ℚ) * (q.num / (q.den : ℚ)) :=
          congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
        _ = _ := mul_div_cancel₀ _ (by exact_mod_cast q.den_nz)
    refine ⟨q.den,q.pos,?_⟩
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, e, map_intCast]
    exact R.intCast_mem _
  | add x y _ _ hx hy =>
    obtain ⟨m,hm,hx⟩ := hx
    obtain ⟨n,hn,hy⟩ := hy
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [Nat.cast_mul, show (m : K)*n*(x+y) = n*(m*x) + m*(n*y) by ring]
    exact R.add_mem (R.mul_mem (R.natCast_mem _) hx) (R.mul_mem (R.natCast_mem _) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨m,hm,hx⟩ := hx
    obtain ⟨n,hn,hy⟩ := hy
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact R.mul_mem hx hy

theorem small_pow {b : K} {B D : ℕ} (hb : RootC.Small b B) {i : ℕ} (hi : i ≤ D) :
    RootC.Small (b^i) ((B+1)^D) := by
  refine ⟨hb.1.pow _, ?_⟩
  intro σ
  rw [map_pow, norm_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((hb.2 σ).trans (by simp)) _).trans
    (pow_le_pow_right₀ (by simp) hi)

theorem using_discr (R : Subalgebra ℤ K) (b : K)
    (hb : Algebra.adjoin ℚ ({b} : Set K) = ⊤) (hr : b ∈ R)
    {D B : ℕ} (hd : Module.finrank ℚ K ≤ D) (hsmall : RootC.Small b B) :
    ∀ z : K, IsIntegral ℤ z → ((capBound D B).factorial : K) * z ∈ R := by
  let hi : IsIntegral ℚ b := Algebra.IsIntegral.isIntegral b
  let p := PowerBasis.ofAdjoinEqTop hi hb
  have hp : p.gen = b := PowerBasis.ofAdjoinEqTop_gen hi hb
  have hdim : p.dim ≤ D := by
    simpa only [Module.finrank_eq_card_basis p.basis, Fintype.card_fin] using hd
  have hs (i : Fin p.dim) : RootC.Small (p.basis i) ((B+1)^D) := by
    rw [p.basis_eq_pow,hp]
    exact small_pow hsmall (i.isLt.le.trans hdim)
  have hbox : RootC.Box (capBound D B) (Algebra.discr ℚ p.basis) :=
    RootC.det_box hdim (Algebra.traceMatrix ℚ p.basis) fun i j =>
      RootC.small_trace ((hs i).mul (hs j)) hd
  obtain ⟨d,hdq,habs⟩ := hbox
  have hdne : d ≠ 0 := by
    intro h
    exact Algebra.discr_not_zero_of_basis ℚ p.basis (by rw [←hdq,h,Int.cast_zero])
  have hdle : d.natAbs ≤ capBound D B := Int.ofNat_le.mp (by simpa using habs)
  have hdvd : d ∣ ((capBound D B).factorial : ℤ) :=
    Int.dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hdne) hdle)
  obtain ⟨k,hk⟩ := hdvd
  intro z hz
  have mem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := p)
    (show IsIntegral ℤ p.gen from hp.symm ▸ hsmall.1) hz
  rw [← hdq, Algebra.smul_def, map_intCast, hp] at mem
  have he : ((capBound D B).factorial : K) = (d : K) * (k : K) := by exact_mod_cast hk
  rw [he, mul_comm (d : K), mul_assoc]
  exact R.mul_mem (R.intCast_mem _) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hr) mem)

theorem bound_ok (a : K) (l : A) (hl : minpoly ℚ a = pol l)
    (ht : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (R : Subalgebra ℤ K) {m : ℕ} (hm : 0 < m) (hr : (m : K) * a ∈ R)
    {w : List ℤ} (hw : RootC.generator l w = true) :
    ∀ z : K, IsIntegral ℤ z →
      ((capBound l.length (radius m w)).factorial : K) * z ∈ R := by
  let p := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) a) ht
  have hd : Module.finrank ℚ K ≤ l.length := by
    rw [Module.finrank_eq_card_basis p.basis,Fintype.card_fin]
    unfold p
    rw [PowerBasis.ofAdjoinEqTop_dim,hl]
    exact ((Polynomial.natDegree_lt_iff_degree_lt
      (by rw [← hl]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral a))).mpr (pol_degree_lt l)).le
  let k := (RootC.iz w).leadingCoeff
  have hhit := RootC.gen_hit a hl hw 0
  have hk : k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hhit.1
  let b := (m : K) * ((k : K) * a)
  have hsmall : RootC.Small b (radius m w) := by
    have h1 : RootC.Small (m : K) m := by
      refine ⟨?_, fun σ => ?_⟩
      · simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (m : ℤ)))
      · simp
    have h2 := RootC.power_small hhit (i := 1) (d := 1) le_rfl
    simpa [b,k,radius] using h1.mul h2
  have hmem : b ∈ R := by
    change (m : K) * ((k : K)*a) ∈ R
    rw [mul_left_comm]
    exact R.mul_mem (R.intCast_mem k) hr
  have htop : Algebra.adjoin ℚ ({b} : Set K) = ⊤ := by
    let T := Algebra.adjoin ℚ ({b} : Set K)
    have hb : b ∈ T := Algebra.subset_adjoin (Set.mem_singleton _)
    have hn : (m : K) * (k : K) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast hk)
    have he : algebraMap ℚ K ((m : ℚ) * k)⁻¹ * b = a := by
      rw [map_inv₀, map_mul, map_natCast, map_intCast]
      change _ * ((m : K) * ((k : K) * a)) = a
      rw [← mul_assoc (m : K), inv_mul_cancel_left₀ hn]
    refine eq_top_iff.mpr (ht.symm.le.trans (Algebra.adjoin_le ?_))
    exact Set.singleton_subset_iff.mpr (he ▸ T.mul_mem (T.algebraMap_mem _) hb)
  exact using_discr R b htop hmem hd hsmall

end Theory



open FieldSysCommon Computable
abbrev Term := ℤ × List ℕ
abbrev Expr := List Term
abbrev Gen := List A

def legal (n : ℕ) (w : Expr) := ∀ t ∈ w, ∀ i ∈ t.2, i < n
def times (x y : Term) : Term := (x.1*y.1,x.2 ++ y.2)

variable {K : Type} [Field K]

def mon (s : List K) (t : Term) : K :=
  (t.1 : K) * (t.2.map (fun i => s.getD i 0)).prod

def eval (s : List K) (w : Expr) := (w.map (mon s)).sum

theorem mul_eval (s : List K) (p q : Expr) :
    eval s (p.flatMap fun x => q.map (times x)) = eval s p * eval s q := by
  have aux (x : Term) : eval s (q.map (times x)) = mon s x * eval s q := by
    induction q with
    | nil => simp [eval]
    | cons y q ih =>
      change mon s (times x y) + eval s (q.map (times x)) =
        mon s x * (mon s y + eval s q)
      rw [ih, mul_add]
      simp only [times, mon, Int.cast_mul, List.map_append, List.prod_append]
      ring
  induction p with
  | nil => simp [eval]
  | cons x p ih =>
    rw [List.flatMap_cons]
    have app (v w : Expr) : eval s (v ++ w) = eval s v + eval s w := by
      simp [eval]
    rw [app, aux, ih]
    change _ = (mon s x + eval s p) * eval s q
    rw [add_mul]

theorem represent [DecidableEq K] (s : List K) (x : K)
    (hx : x ∈ Algebra.adjoin ℤ (s.toFinset : Set K)) :
    ∃ w, legal s.length w ∧ eval s w = x := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    exact ⟨[(1,[i])], by simp [legal,hi], by simp [eval, mon, hi]⟩
  | algebraMap z => exact ⟨[(z,[])], by simp [legal], by simp [eval,mon]⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨p, hp, rfl⟩ := h₁
    obtain ⟨q, hq, rfl⟩ := h₂
    refine ⟨p ++ q, ?_, by simp [eval]⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (hp t) (hq t)
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨p, hp, rfl⟩ := h₁
    obtain ⟨q, hq, rfl⟩ := h₂
    refine ⟨_, ?_, mul_eval s p q⟩
    intro t ht
    obtain ⟨a,ha,hmap⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hmap
    intro i hi
    exact (List.mem_append.mp hi).elim (hp a ha i) (hq b hb i)

noncomputable section

def product (s : Gen) (is : List ℕ) : A :=
  is.foldr (fun i r => mulA (s.getD i []) r) [1]

def encodeMon (s : Gen) (t : Term) : A := mulA [t.1] (product s t.2)

def compile (s : Gen) (w : Expr) : A :=
  w.foldr (fun t r => addA (encodeMon s t) r) []

theorem productC : Computable₂ product := by
  have step : Computable₂ (fun (z : Gen × List ℕ) (p : ℕ × A) =>
      mulA (z.1.getD p.1 []) p.2) :=
    (mulAC.comp ((Primrec.list_getD []).to_comp.comp (fst.comp fst) (fst.comp snd))
      (snd.comp snd)).to₂
  exact (foldC snd (const [1]) step).to₂

theorem encodeMonC : Computable₂ encodeMon :=
  (mulAC.comp (list_cons.comp (RootC.intRatP.to_comp.comp (fst.comp snd)) (const []))
      (productC.comp fst (snd.comp snd))).to₂

theorem compileC : Computable₂ compile := by
  have step : Computable₂ (fun (z : Gen × Expr) (p : Term × A) =>
      addA (encodeMon z.1 p.1) p.2) :=
    (addAC.comp (encodeMonC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const []) step).to₂

variable [NumberField K] (a : K)

theorem product_spec (s : Gen) (is : List ℕ) :
    val a (product s is) = (is.map (fun i => (s.map (val a)).getD i 0)).prod := by
  induction is with
  | nil => simp [product, val, pol]
  | cons i is ih =>
    change val a (mulA (s.getD i []) (product s is)) = _
    have get : (s.map (val a)).getD i 0 = val a (s.getD i []) := by
      simpa only [show val a [] = 0 by simp [val,pol]] using s.getD_map [] (n := i) (val a)
    rw [val_mulA, ih, List.map_cons, List.prod_cons, get]

theorem compile_spec (s : Gen) (w : Expr) : val a (compile s w) = eval (s.map (val a)) w := by
  induction w with
  | nil => simp [compile,val,pol,eval]
  | cons t w ih =>
    change val a (addA (mulA [t.1] (product s t.2)) (compile s w)) =
      mon (s.map (val a)) t + eval (s.map (val a)) w
    rw [val_addA, val_mulA, product_spec, ih]
    have coeff : val a [(t.1 : ℚ)] = (t.1 : K) := by simp [val,pol]
    rw [coeff]
    rfl

theorem eval_mem (s : List K) (w : Expr) :
    eval s w ∈ Algebra.adjoin ℤ (s.toFinset : Set K) := by
  let R := Algebra.adjoin ℤ (s.toFinset : Set K)
  apply R.list_sum_mem
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  refine R.mul_mem (R.intCast_mem _) (R.list_prod_mem ?_)
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  by_cases h : i < s.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
    exact Algebra.subset_adjoin (List.mem_toFinset.mpr (List.getElem_mem h))
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt h)]
    exact R.zero_mem

abbrev Data := A × Gen
abbrev Cert := ℕ × Expr × List ℤ

def lin (m : ℕ) : A := [0, (m : ℚ)]

def accepts (u : Data) (v : Cert) : Bool :=
  RootC.generator u.1 v.2.2 && eqA u.1 (compile u.2 v.2.1) (lin (v.1+1))

def answer (u : Data) (v : Cert) : ℕ :=
  (capBound u.1.length (radius (v.1+1) v.2.2)).factorial

theorem linC : Computable lin := by
  have hc : Computable (fun m : ℕ => (m : ℚ)) := by
    refine (RootC.intRatP.to_comp.comp primrec_int_ofNat.to_comp).of_eq ?_
    intro m
    simp
  exact list_cons.comp (const 0) (list_cons.comp hc (const []))

theorem acceptsC : Computable₂ accepts := by
  have x : Computable (fun u : Data × Cert => compile u.1.2 u.2.2.1) :=
    compileC.comp (snd.comp fst) (fst.comp (snd.comp snd))
  have y : Computable (fun u : Data × Cert => lin (u.2.1+1)) :=
    linC.comp (succ.comp (fst.comp snd))
  exact (Primrec.and.to_comp.comp
    (RootC.generatorC.comp (fst.comp fst) (snd.comp (snd.comp snd)))
    (eqAC.comp ((fst.comp fst).pair (x.pair y)))).to₂

theorem answerC : Computable₂ answer :=
  (factorialP.to_comp.comp (capBoundP.to_comp.comp (list_length.comp (fst.comp fst))
    (radiusP.to_comp.comp (succ.comp (fst.comp snd)) (snd.comp (snd.comp snd))))).to₂

theorem lin_spec (m : ℕ) : val a (lin m) = (m : K) * a := by
  simp [lin,val,pol,List.zipIdx]

theorem pass {l : A} (hl : minpoly ℚ a = pol l) (s : Gen) (v : Cert) :
    accepts (l,s) v = true ↔ RootC.generator l v.2.2 = true ∧
      eval (s.map (val a)) v.2.1 = ((v.1+1 : ℕ) : K) * a := by
  simp only [accepts, Bool.and_eq_true, eqA_iff a hl, compile_spec, lin_spec]

theorem exists_cert {l : A} (hl : minpoly ℚ a = pol l) (s : Gen)
    (hs : Algebra.adjoin ℚ (↑(s.map (val a)).toFinset : Set K) = ⊤) :
    ∃ v : Cert, accepts (l,s) v = true := by
  obtain ⟨w,hw⟩ := RootC.generator_exists a hl
  obtain ⟨m,hm,hma⟩ := multiple_mem (↑(s.map (val a)).toFinset : Set K) a
    (by rw [hs]; trivial)
  obtain ⟨e,_,he⟩ := represent _ _ hma
  refine ⟨(m-1,e,w),(pass a hl _ _).mpr ⟨hw,?_⟩⟩
  simpa [Nat.sub_add_cancel hm] using he

end
end UniformMultiple

open UniformMultiple in
theorem Conjectures.CenterManuscripts.SubringIntegralMultiplier : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); ∃ f : A × B →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∃ c ∈ f (l,s), 0 < c ∧ ∀ x : K, IsIntegral ℤ x → (c : K)*x ∈ R a s) := by
  classical
  intro A P pol valid val Z B T S R O
  obtain ⟨g,hg,hpass⟩ := FieldSysCommon.search acceptsC
  refine ⟨fun u => (g u).map (answer u), hg.map answerC, ?_⟩
  intro K _ _ a l hv s hs
  obtain ⟨v,hv',ht⟩ := hpass (l,s) (exists_cert a hv.1 s hs)
  obtain ⟨hw,he⟩ := (pass a hv.1 s v).mp ht
  refine ⟨answer (l,s) v, Part.mem_map _ hv', Nat.factorial_pos _, ?_⟩
  exact bound_ok a l hv.1 hv.2 (R a s) (Nat.succ_pos v.1)
    (he ▸ eval_mem (s.map (val a)) v.2.1) hw
