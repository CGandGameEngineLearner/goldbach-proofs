import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily
import Conjectures.CenterManuscripts.SubringUniversalShift

/- A uniform reduction by varying a single generator.

We represent a tagged enumeration by a fixed quadratic system. The two
reserved soluble indices 0 and 1 supply the endpoints of an affine family.
We use the jets and finiteness results of QuinticCompleteFamily for a fixed
subring, placing a variable intermediate ring between that subring and a
larger ring on which the index can be read back from the first branch.

The jet closure and reverse implication in loose and backwards are adapted
from jiazhenz026, QuinticCompleteFamily/Good.lean and Back.lean in
CGandGameEngineLearner/goldbach-proofs, Apache License 2.0
(https://www.apache.org/licenses/LICENSE-2.0). They are modified to read
the distinguished input through a ratio of two first-branch functionals,
while keeping the quintic parameter zero. -/

namespace QER

abbrev Input := ℕ × List (List (ℤ × List ℕ))

def valid (s : Input) (n : List ℤ) : Prop :=
  n.length = s.1 ∧ ∀ g ∈ s.2,
    (g.map (fun a => a.1 * ((List.range s.1).map
      (fun i => (n[i]?.getD 0)^(a.2[i]?.getD 0))).prod)).sum = 0

set_option maxHeartbeats 2400000 in
private theorem powerP (hmul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ)) : Primrec₂ (fun z : ℤ => fun n : ℕ => z ^ n) := by
  have hs : Primrec₂ (fun z : ℤ => fun w : ℕ × ℤ => w.2 * z) :=
    hmul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  refine (Primrec.nat_rec (Primrec.const (1:ℤ)) hs).of_eq ?_
  intro z n
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

set_option maxHeartbeats 2400000 in
private theorem prodP (hmul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ)) : Primrec (fun l : List ℤ => l.prod) := by
  have hs : Primrec₂ (fun _ : List ℤ => fun w : ℤ × ℤ => w.1 * w.2) :=
    hmul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.id (Primrec.const (1:ℤ)) hs).of_eq
    fun _ => List.prod_eq_foldr.symm

set_option maxHeartbeats 2400000 in
private theorem sumP (hadd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ)) : Primrec (fun l : List ℤ => l.sum) := by
  have hs : Primrec₂ (fun _ : List ℤ => fun w : ℤ × ℤ => w.1 + w.2) :=
    hadd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.id (Primrec.const (0:ℤ)) hs).of_eq
    fun _ => List.sum_eq_foldr.symm

set_option maxHeartbeats 2400000 in
private theorem termP (hmul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ)) : Primrec₂ (fun p : ℕ × List ℤ => fun a : ℤ × List ℕ =>
    a.1 * ((List.range p.1).map (fun i =>
      (p.2[i]?.getD 0)^(a.2[i]?.getD 0))).prod) := by
  let U := (ℕ × List ℤ) × (ℤ × List ℕ)
  have hx : Primrec₂ (fun u : U => fun i : ℕ => u.1.2[i]?.getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 0)
  have hd : Primrec₂ (fun u : U => fun i : ℕ => u.2.2[i]?.getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 0)
  have hp : Primrec₂ (fun u : U => fun i : ℕ => (u.1.2[i]?.getD 0)^(u.2.2[i]?.getD 0)) :=
    (powerP hmul).comp₂ hx hd
  exact hmul.comp (Primrec.fst.comp Primrec.snd)
    ((prodP hmul).comp (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hp))

set_option maxHeartbeats 2400000 in
private theorem validP (hadd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ)) (hmul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ)) : PrimrecRel valid := by
  have hg : PrimrecRel (fun g : List (ℤ × List ℕ) => fun p : ℕ × List ℤ =>
      (g.map (fun a => a.1 * ((List.range p.1).map
        (fun i => (p.2[i]?.getD 0)^(a.2[i]?.getD 0))).prod)).sum = 0) :=
    Primrec.eq.comp ((sumP hadd).comp (Primrec.list_map Primrec.fst
      ((termP hmul).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)) (Primrec.const 0)
  exact (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).and
    (hg.forall_mem_list.comp (Primrec.snd.comp Primrec.fst)
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))

/- Reserve the inputs 0 and 1 as soluble. All other inputs carry the
   canonical code of a list of equations. -/
private def tagged (e : ℕ) (n : ℕ) : Prop :=
  e < 2 ∨ valid (Denumerable.ofNat Input (e - 2)) (Denumerable.ofNat (List ℤ) n)

set_option maxHeartbeats 2400000 in
private theorem searchRE (h : PrimrecRel valid) :
    REPred fun e : ℕ => ∃ n : ℕ, tagged e n := by
  classical
  have ht : PrimrecPred (fun p : ℕ × ℕ => tagged p.1 p.2) :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.const 2)).or
      (h.comp ((Primrec.ofNat Input).comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)))
        ((Primrec.ofNat (List ℤ)).comp Primrec.snd))
  have hs : Partrec (fun e : ℕ => Nat.rfind (fun n => Part.some (decide (tagged e n)))) :=
    Partrec.rfind ht.decide.to_comp.partrec
  refine hs.dom_re.of_eq fun e => ?_
  refine (@Nat.rfind_dom (fun n => Part.some (decide (tagged e n)))).trans ?_
  constructor
  · rintro ⟨n,hn,_⟩
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by simp [hn],fun {_} _ => trivial⟩

set_option maxHeartbeats 2400000 in
private theorem quadList (W : ℕ → Prop) (hW : REPred W)
    (hq : ∀ (V : (Fin 1 → ℕ) → Prop), REPred V →
      ∃ (m : ℕ) (Qs : List (MvPolynomial (Fin 1 ⊕ Fin m) ℤ)),
      (∀ q ∈ Qs, q.totalDegree ≤ 2) ∧
      ∀ v : Fin 1 → ℕ, V v ↔ ∃ t : Fin m → ℤ,
        ∀ q ∈ Qs, MvPolynomial.eval (Sum.elim (fun i => (v i : ℤ)) t) q = 0) :
    ∃ (k : ℕ) (Qs : List (MvPolynomial (Fin (k+1)) ℤ)),
      (∀ q ∈ Qs, q.totalDegree ≤ 2) ∧
      ∀ e : ℕ, W e ↔ ∃ z : Fin (k+1) → ℤ, z 0 = (e:ℤ) ∧
        ∀ q ∈ Qs, MvPolynomial.eval z q = 0 := by
  have hc : Computable fun v : Fin 1 → ℕ => v 0 :=
    Computable.fin_app.comp Computable.id (Computable.const 0)
  have hV : REPred fun v : Fin 1 → ℕ => W (v 0) := Partrec.comp hW hc
  obtain ⟨m,ps,hdeg,hps⟩ := hq _ hV
  let σ : Fin 1 ⊕ Fin m → Fin (m + 1) := Sum.elim (fun _ => 0) Fin.succ
  refine ⟨m,ps.map (MvPolynomial.rename σ),?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact (MvPolynomial.totalDegree_rename_le σ p).trans (hdeg p hp)
  · intro e
    refine (hps (fun _ => e)).trans ?_
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨Fin.cons (e:ℤ) w,rfl,?_⟩
      intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      rw [MvPolynomial.eval_rename]
      have hu : (Fin.cons (e:ℤ) w : Fin (m+1) → ℤ) ∘ σ =
          Sum.elim (fun _ => (e:ℤ)) w := by
        funext i
        cases i <;> simp [σ]
      rw [hu]
      exact hw p hp
    · rintro ⟨z,h0,hz⟩
      refine ⟨fun i => z i.succ,?_⟩
      intro p hp
      have ht := hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      have hu : z ∘ σ = Sum.elim (fun _ => (e:ℤ)) (fun i => z i.succ) := by
        funext i
        cases i <;> simp [σ,h0]
      rwa [MvPolynomial.eval_rename,hu] at ht

set_option maxHeartbeats 2400000 in
theorem represented : ∃ (j : Input → ℕ) (k : ℕ) (Qs : List (MvPolynomial (Fin (k+1)) ℤ)),
    Computable j ∧ (∀ q ∈ Qs, q.totalDegree ≤ 2) ∧
    (∃ z : Fin (k+1) → ℤ, z 0 = 0 ∧ ∀ q ∈ Qs, MvPolynomial.eval z q = 0) ∧
    (∃ z : Fin (k+1) → ℤ, z 0 = 1 ∧ ∀ q ∈ Qs, MvPolynomial.eval z q = 0) ∧
    ∀ s, (∃ n, valid s n) ↔ (∃ z : Fin (k+1) → ℤ, z 0 = (j s:ℤ) ∧
      ∀ q ∈ Qs, MvPolynomial.eval z q = 0) := by
  have hv := validP ShiftArithmetic.primrec_int_add ShiftArithmetic.primrec_int_mul
  obtain ⟨k,Qs,hdeg,hQs⟩ := quadList _ (searchRE hv) (DprmCore.dprm_quad' 1)
  let j := fun s : Input => Encodable.encode s + 2
  have hj : Computable j := (Primrec.nat_add.comp Primrec.encode (Primrec.const 2)).to_comp
  refine ⟨j,k,Qs,hj,hdeg,?_,?_,?_⟩
  · simpa only [Nat.cast_zero] using (hQs 0).mp ⟨0,Or.inl (by decide)⟩
  · simpa only [Nat.cast_one] using (hQs 1).mp ⟨0,Or.inl (by decide)⟩
  · intro s
    rw [← hQs (j s)]
    have hn : ¬ j s < 2 := by unfold j; omega
    have hu : Denumerable.ofNat Input (j s - 2) = s := by
      rw [show j s - 2 = Encodable.encode s by unfold j; omega,Denumerable.ofNat_encode]
    simp only [tagged,hn,false_or,hu]
    constructor
    · rintro ⟨n,h⟩
      refine ⟨Encodable.encode n,?_⟩
      rwa [Denumerable.ofNat_encode]
    · rintro ⟨n,h⟩
      exact ⟨_,h⟩

end QER

namespace QER
noncomputable section
open Polynomial

abbrev Fr := List ℤ × List ℤ

def val (a : List ℤ) : RatFunc ℚ :=
  a.foldr (fun z t => (z : RatFunc ℚ) + RatFunc.X*t) 0

def frac (a : Fr) : RatFunc ℚ := val a.1 / val a.2

private def coeffList (n : ℕ) (p : ℤ[X]) := List.ofFn (fun i : Fin n => p.coeff i)

set_option maxHeartbeats 2400000 in
private theorem val_coeff (n : ℕ) (p : ℤ[X]) (h : ∀ i, n ≤ i → p.coeff i = 0) :
    val (coeffList n p) = aeval (RatFunc.X : RatFunc ℚ) p := by
  induction n generalizing p with
  | zero =>
    have h0 : p = 0 := by ext i; rw [h i (Nat.zero_le _), coeff_zero]
    simp [coeffList, val, h0]
  | succ n ih =>
    have h' : coeffList (n+1) p = p.coeff 0 :: coeffList n p.divX := by
      simp [coeffList, List.ofFn_succ, coeff_divX]
    rw [h']
    change (p.coeff 0 : RatFunc ℚ) + RatFunc.X * val (coeffList n p.divX) = _
    rw [ih p.divX (by intro i hi; rw [coeff_divX, h _ (Nat.succ_le_succ hi)])]
    have hs := congrArg (aeval (RatFunc.X : RatFunc ℚ)) (X_mul_divX_add p)
    rw [map_add, map_mul, aeval_X, aeval_C, eq_intCast, add_comm] at hs
    exact hs

set_option maxHeartbeats 2400000 in
private theorem clearDenom (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (a : ℤ), (a : RatFunc ℚ) ≠ 0 ∧
      aeval (RatFunc.X : RatFunc ℚ) P = (a : RatFunc ℚ) * algebraMap ℚ[X] (RatFunc ℚ) p := by
  obtain ⟨a,ha,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, a, ?_, ?_⟩
  · exact_mod_cast nonZeroDivisors.ne_zero ha
  · let : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    have ht : (algebraMap ℚ (RatFunc ℚ)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (RatFunc ℚ) :=
      Subsingleton.elim _ _
    rw [aeval_eq_aeval_map ht, h, zsmul_eq_mul, map_mul, map_intCast]
    exact congrArg ((a:RatFunc ℚ) * ·) (RatFunc.aeval_X_left_eq_algebraMap p)

set_option maxHeartbeats 2400000 in
private theorem represent (x : RatFunc ℚ) :
    ∃ P Q : ℤ[X], aeval (RatFunc.X : RatFunc ℚ) Q ≠ 0 ∧
      x = aeval (RatFunc.X : RatFunc ℚ) P / aeval (RatFunc.X : RatFunc ℚ) Q := by
  induction x using RatFunc.induction_on with
  | f p q hq =>
    obtain ⟨P,a,ha,hP⟩ := clearDenom p
    obtain ⟨Q,b,hb,hQ⟩ := clearDenom q
    refine ⟨P*C b, Q*C a, ?_, ?_⟩
    · rw [map_mul, hQ, aeval_C, eq_intCast]
      exact mul_ne_zero (mul_ne_zero hb (RatFunc.algebraMap_ne_zero hq)) ha
    · rw [map_mul, map_mul, aeval_C, aeval_C, eq_intCast, eq_intCast, hP, hQ]
      have hq' := RatFunc.algebraMap_ne_zero hq
      field_simp

set_option maxHeartbeats 2400000 in
private theorem linearList (P Q : ℤ[X]) :
    ∃ h : ℕ → List ℤ, Primrec h ∧ ∀ e,
      val (h e) = aeval (RatFunc.X : RatFunc ℚ) P + (e : RatFunc ℚ)*aeval (RatFunc.X : RatFunc ℚ) Q := by
  let n := max P.natDegree Q.natDegree + 1
  refine ⟨fun e => coeffList n (P + C (e : ℤ)*Q), ?_, ?_⟩
  · exact Primrec.list_ofFn (f := fun (i : Fin n) (e : ℕ) => (P + C (e : ℤ)*Q).coeff i)
      (fun i => by
        simp only [coeff_add, coeff_C_mul]
        exact ShiftArithmetic.primrec_int_add.comp (Primrec.const (P.coeff i))
          (ShiftArithmetic.primrec_int_mul.comp ShiftArithmetic.primrec_int_ofNat
            (Primrec.const (Q.coeff i))))
  · intro e
    rw [val_coeff, map_add, map_mul, aeval_C, eq_intCast, Int.cast_natCast]
    intro i hi
    have hp : P.natDegree < i := lt_of_le_of_lt (le_max_left _ Q.natDegree) hi
    have hq : Q.natDegree < i := lt_of_le_of_lt (le_max_right P.natDegree _) hi
    rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hp, coeff_eq_zero_of_natDegree_lt hq,
      mul_zero, add_zero]

set_option maxHeartbeats 2400000 in
private theorem linearFrac (x y : RatFunc ℚ) :
    ∃ h : ℕ → Fr, Primrec h ∧ ∀ e, frac (h e) = x + (e:RatFunc ℚ)*y := by
  obtain ⟨P,Q,hQ,rfl⟩ := represent x
  obtain ⟨R,S,hS,rfl⟩ := represent y
  obtain ⟨h,hh,hval⟩ := linearList (P*S) (R*Q)
  let den := coeffList ((Q*S).natDegree+1) (Q*S)
  have hd : val den = aeval (RatFunc.X : RatFunc ℚ) (Q*S) :=
    val_coeff _ _ (fun i hi => coeff_eq_zero_of_natDegree_lt hi)
  refine ⟨fun e => (h e,den), hh.pair (Primrec.const den), ?_⟩
  intro e
  change val (h e) / val den = _
  rw [hval, hd, map_mul, map_mul, map_mul]
  field_simp

/- The fixed generators only require finitely many constant codes.
   One additional code varies affinely with the input. -/
set_option maxHeartbeats 2400000 in
theorem produce (A : Subalgebra ℤ (RatFunc ℚ)) (hA : A.FG) (x y : RatFunc ℚ) :
    ∃ g : ℕ → List Fr, Computable g ∧ ∀ e : ℕ,
      Algebra.adjoin ℤ (frac '' (((g e).toFinset) : Set Fr)) =
        A ⊔ Algebra.adjoin ℤ {x + (e:RatFunc ℚ)*y} := by
  classical
  obtain ⟨s,hs⟩ := hA
  have rep (u : RatFunc ℚ) : ∃ a : Fr, frac a = u := by
    obtain ⟨h,_,hv⟩ := linearFrac u 0
    exact ⟨h 0,by rw [hv,mul_zero,add_zero]⟩
  choose φ hφ using rep
  let l := s.toList.map φ
  have himg : frac '' (l.toFinset : Set Fr) = (s : Set (RatFunc ℚ)) := by
    ext u
    constructor
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      rw [hφ]
      exact Finset.mem_toList.mp hv
    · intro hu
      exact ⟨φ u,List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu,rfl⟩),hφ _⟩
  obtain ⟨h,hh,hv⟩ := linearFrac x y
  refine ⟨fun e => h e :: l,(Primrec.list_cons.comp hh (Primrec.const l)).to_comp, ?_⟩
  intro e
  have hu : ((h e :: l).toFinset : Set Fr) = insert (h e) (l.toFinset : Set Fr) := by
    ext; simp
  rw [hu,Set.image_insert_eq,himg,hv,← Set.singleton_union,Algebra.adjoin_union,hs,sup_comm]

end
end QER

namespace QER
open QCF Polynomial
noncomputable section

/- Here the input is read from the first jet coordinate, independently of
   the second branch. The equation defining the point remains fixed. -/
def looseLin {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ) (v : ℚ[X]) : Prop :=
  (∀ q ∈ qs, Phi q v = 0) ∧ Phi (MvPolynomial.X (0:Fin (k+1))) v =
    (e:ℚ) * Phi (1 : MvPolynomial (Fin (k+1)) ℤ) v

set_option maxHeartbeats 2400000 in
theorem looseLin_zero {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ) :
    looseLin qs e 0 :=
  ⟨fun q _ => Phi_zero q, by rw [Phi_zero, Phi_zero, mul_zero]⟩

set_option maxHeartbeats 2400000 in
theorem looseLin_add {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ)
    {v w : ℚ[X]} (hv : looseLin qs e v) (hw : looseLin qs e w) : looseLin qs e (v+w) := by
  refine ⟨fun q hq => by rw [Phi_add, hv.1 q hq, hw.1 q hq, add_zero], ?_⟩
  rw [Phi_add, Phi_add, hv.2, hw.2, mul_add]

set_option maxHeartbeats 2400000 in
theorem looseLin_smul {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ)
    (c : ℚ) {v : ℚ[X]} (hv : looseLin qs e v) : looseLin qs e (C c * v) := by
  refine ⟨fun q hq => by rw [Phi_smul, hv.1 q hq, mul_zero], ?_⟩
  rw [Phi_smul, Phi_smul, hv.2, mul_left_comm]

def looseGood {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ) (b : BB (k+1)) : Prop :=
  ∃ (g : ℚ) (v1 v2 : ℚ[X]), v1.natDegree < dd (k+1) ∧ v2.natDegree < dd (k+1) ∧
    looseLin qs e v1 ∧ rL (k+1) 3 b = mkN (Jl (k+1)) 3 (C g + Jl (k+1)^2 * v1) ∧
    rJ (k+1) 3 b = mkN (Jq (k+1)) 3 (C g + Jq (k+1)^2 * v2)

def loose {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ) :
    Subalgebra ℤ (BB (k+1)) :=
  Algebra.adjoin ℤ {x | looseGood qs e x}

set_option maxHeartbeats 2400000 in
theorem loose_closed {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ)
    (w : BB (k+1)) (h : w ∈ loose qs e) : looseGood qs e w := by
  unfold loose at h
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r =>
    refine ⟨r, 0, 0, by rw [natDegree_zero]; exact dd_pos _,
      by rw [natDegree_zero]; exact dd_pos _, looseLin_zero qs e, ?_, ?_⟩ <;> simp
  | add a b _ _ ha hb =>
    obtain ⟨g1, v1, w1, d1, e1, l1, ra, sa⟩ := ha
    obtain ⟨g2, v2, w2, d2, e2, l2, rb, sb⟩ := hb
    refine ⟨g1 + g2, v1 + v2, w1 + w2, lt_of_le_of_lt (natDegree_add_le _ _) (max_lt d1 d2),
      lt_of_le_of_lt (natDegree_add_le _ _) (max_lt e1 e2), looseLin_add qs e l1 l2, ?_, ?_⟩
    · rw [map_add, ra, rb, ← map_add, C_add]; congr 1; ring
    · rw [map_add, sa, sb, ← map_add, C_add]; congr 1; ring
  | mul a b _ _ ha hb =>
    obtain ⟨g1, v1, w1, d1, e1, l1, ra, sa⟩ := ha
    obtain ⟨g2, v2, w2, d2, e2, l2, rb, sb⟩ := hb
    refine ⟨g1 * g2, C g1 * v2 + C g2 * v1, C g1 * w2 + C g2 * w1,
      deg_mix _ _ _ _ _ d1 d2, deg_mix _ _ _ _ _ e1 e2,
      looseLin_add qs e (looseLin_smul qs e g1 l2) (looseLin_smul qs e g2 l1), ?_, ?_⟩
    · rw [map_mul, ra, rb, jet_mul]
    · rw [map_mul, sa, sb, jet_mul]

set_option maxHeartbeats 2400000 in
theorem mem_loose {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ) (b : BB (k+1)) :
    b ∈ loose qs e ↔
    ∃ (g : ℚ) (v1 v2 : ℚ[X]), v1.natDegree < dd (k+1) ∧ v2.natDegree < dd (k+1) ∧
    ((∀ q ∈ qs, Phi q v1 = 0) ∧ Phi (MvPolynomial.X (0:Fin (k+1))) v1 =
      (e:ℚ) * Phi (1 : MvPolynomial (Fin (k+1)) ℤ) v1) ∧
    rL (k+1) 3 b = mkN (Jl (k+1)) 3 (C g + Jl (k+1)^2 * v1) ∧
    rJ (k+1) 3 b = mkN (Jq (k+1)) 3 (C g + Jq (k+1)^2 * v2) :=
  ⟨loose_closed qs e b, fun h => Algebra.subset_adjoin (show looseGood qs e b from h)⟩

set_option maxHeartbeats 2400000 in
theorem looseLin_iff {k : ℕ} (qs : List (MvPolynomial (Fin (k+1)) ℤ))
    (hq : ∀ q ∈ qs, q.totalDegree ≤ 2) (n : Fin (k+1) → ℤ) (e : ℕ) :
    looseLin qs e (V1 n) ↔ n 0 = (e:ℤ) ∧ ∀ q ∈ qs, MvPolynomial.eval n q = 0 := by
  have hP (q : MvPolynomial (Fin (k+1)) ℤ) (h : q.totalDegree ≤ 2) :
      Phi q (V1 n) = (-9 / 1088) * ((MvPolynomial.eval n q : ℤ) : ℚ) := by
    rw [V1, Phi_smul, Phi_Mq q h]
  unfold looseLin
  rw [hP (MvPolynomial.X 0) (by simp), hP 1 (by simp), MvPolynomial.eval_X, map_one]
  push_cast
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨?_,fun q h => ?_⟩
    · have : (n 0:ℚ) = (e:ℚ) := by linarith
      exact_mod_cast this
    · have he := h1 q h
      rw [hP q (hq q h)] at he
      have : ((MvPolynomial.eval n q : ℤ):ℚ) = 0 := by linarith
      exact_mod_cast this
  · rintro ⟨h1,h2⟩
    refine ⟨fun q h => by rw [hP q (hq q h),h2 q h]; simp,?_⟩
    rw [h1]; push_cast; ring

set_option maxHeartbeats 2400000 in
theorem backwards (k : ℕ) (qs : List (MvPolynomial (Fin (k+1)) ℤ))
    (hq : ∀ q ∈ qs, q.totalDegree ≤ 2) (e : ℕ) (x y : BB (k+1))
    (hx : x ∈ loose qs e) (hy : y ∈ loose qs e) (h : qq 0 (io (k+1) x) (io (k+1) y)) :
    ∃ n : Fin (k+1) → ℤ, n 0 = (e:ℤ) ∧ ∀ q ∈ qs, MvPolynomial.eval n q = 0 := by
  letI := isDomainAway (FA (k+1)) (FA_ne (k+1))
  letI := charZeroAway (FA (k+1)) (FA_ne (k+1))
  letI := intClosedAway (FA (k+1)) (FA_ne (k+1))
  have hres := qq_res (k+1) 0 x y h
  obtain ⟨u, ⟨hf, hg, hdvd, h17⟩, -⟩ := Conjectures.CenterManuscripts.QuinticNormalParameter
    (BB (k+1)) (not_unit_17 (FA (k+1)) (FA_prim (k+1))) 0 x y hres
  have hux : u * (7 + 17 * x) = (u - 1)^2 * (u - 2) * (1 + 17 * ((0:ℕ):BB (k+1)) * (u - 1)) := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat] at hg
    linear_combination -hg
  have huy : u * (14 + 17 * y) = (u - 1)^3 * (u - 2)^2 := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_add, eval_ofNat] at hf
    linear_combination -hf
  obtain ⟨v,hv⟩ := hdvd
  obtain ⟨s,hs,a,ha,kk,n,hu⟩ := divisor_four (k+1) u v hv.symm
  obtain ⟨γ, _, _, -, -, -, hyl, hyj⟩ := (mem_loose qs e y).mp hy
  have hyL : rL (k+1) 2 y = mkN (Jl (k+1)) 2 (C γ) := by
    rw [← prj_rho _ _ _ (by norm_num : 2 ≤ 3), hyl, low_of_good _ _ _ _ le_rfl]
  have hyJ : rJ (k+1) 1 y = mkN (Jq (k+1)) 1 (C γ) := by
    rw [← prj_rho _ _ _ (by norm_num : 1 ≤ 3), hyj, low_of_good _ _ _ _ (by norm_num)]
  rw [hu] at h17 huy
  obtain ⟨rfl,rfl,rfl⟩ := pin (k+1) s hs a ha kk n y γ h17 huy hyL hyJ
  have hU : u = uU (k+1) n := by rw [hu, uU_form]
  rw [hU] at hux
  obtain ⟨h1, -⟩ := jets_x (k+1) n x 0 hux
  obtain ⟨_,v1,_,d1,-,hlin,hxl,-⟩ := (mem_loose qs e x).mp hx
  rw [hxl] at h1
  obtain ⟨-,e1⟩ := rep_unique _ (k+1) (Jl_degree (k+1)) _ _ _ _ d1 (V1_natDeg n) h1
  rw [e1] at hlin
  exact ⟨n,(looseLin_iff qs hq n e).mp hlin⟩

end
end QER

namespace QER
open Polynomial QCF
noncomputable section

variable {k : ℕ}

def more (qs : List (MvPolynomial (Fin (k+1)) ℤ)) :=
  (1 : MvPolynomial (Fin (k+1)) ℤ) :: MvPolynomial.X 0 :: qs

def mix (a b : Fin (k+1) → ℤ) (e : ℕ) :=
  Xn (k+1) a 0 + (e : BB (k+1)) * (Xn (k+1) b 0 - Xn (k+1) a 0)

set_option maxHeartbeats 2400000 in
theorem included (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (e : ℕ) :
    Ap (more qs) ≤ loose qs e := by
  intro w hw
  obtain ⟨g, v, t, hv, ht, ⟨h, _⟩, hr, hs⟩ := (mem_Ap _ _).mp hw
  refine (mem_loose _ _ _).mpr ⟨g, v, t, hv, ht, ⟨fun q hq => h q (by simp [more, hq]), ?_⟩, hr, hs⟩
  rw [h _ (by simp [more]), h 1 (by simp [more]), mul_zero]

def blend (a b : Fin (k+1) → ℤ) (e : ℕ) :=
  V1 a + C (e:ℚ) * (V1 b - V1 a)

set_option maxHeartbeats 2400000 in
theorem blend_deg (a b : Fin (k+1) → ℤ) (e : ℕ) :
    (blend a b e).natDegree < dd (k+1) :=
  lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (V1_natDeg a)
    (lt_of_le_of_lt (natDegree_C_mul_le _ _)
      (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (V1_natDeg b) (V1_natDeg a)))))

set_option maxHeartbeats 2400000 in
theorem Phi_diff (q : MvPolynomial (Fin (k+1)) ℤ) (v w : ℚ[X]) :
    Phi q (v - w) = Phi q v - Phi q w := by
  rw [eq_sub_iff_add_eq, ← Phi_add, sub_add_cancel]

set_option maxHeartbeats 2400000 in
theorem phiV (n : Fin (k+1) → ℤ) (q : MvPolynomial (Fin (k+1)) ℤ) (h : q.totalDegree ≤ 2) :
    Phi q (V1 n) = (-9 / 1088) * ((MvPolynomial.eval n q : ℤ) : ℚ) := by
  rw [V1, Phi_smul, Phi_Mq q h]

set_option maxHeartbeats 2400000 in
theorem blendPhi (a b : Fin (k+1) → ℤ) (e : ℕ) (q : MvPolynomial (Fin (k+1)) ℤ)
    (h : q.totalDegree ≤ 2) :
    Phi q (blend a b e) = (-9 / 1088) * ((MvPolynomial.eval a q : ℤ) : ℚ) +
      e * ((-9 / 1088) * ((MvPolynomial.eval b q : ℤ) : ℚ) -
           (-9 / 1088) * ((MvPolynomial.eval a q : ℤ) : ℚ)) := by
  rw [blend, Phi_add, Phi_smul, Phi_diff, phiV _ _ h, phiV _ _ h]

set_option maxHeartbeats 2400000 in
theorem mix_jets (a b : Fin (k+1) → ℤ) (e : ℕ) :
    rL (k+1) 3 (mix a b e) = mkN (Jl (k+1)) 3 (C (-7/17) + Jl (k+1)^2 * blend a b e) ∧
    rJ (k+1) 3 (mix a b e) = mkN (Jq (k+1)) 3 (C (-7/17) + Jq (k+1)^2 * V2 0) := by
  obtain ⟨ha, ha'⟩ := jets_x (k+1) a _ 0 (Xn_eq (k+1) a 0)
  obtain ⟨hb, hb'⟩ := jets_x (k+1) b _ 0 (Xn_eq (k+1) b 0)
  constructor
  · rw [mix, map_add, map_mul, map_natCast, map_sub, ha, hb,
        ← map_sub, ← map_natCast (mkN (Jl (k+1)) 3) e, ← map_mul, ← map_add]
    congr 1
    rw [blend, map_natCast]
    ring
  · rw [mix, map_add, map_mul, map_sub, ha', hb', sub_self, mul_zero, add_zero]

set_option maxHeartbeats 2400000 in
theorem mix_mem (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (hq : ∀ q ∈ qs, q.totalDegree ≤ 2)
    (a b : Fin (k+1) → ℤ) (ha : a 0 = 0) (hb : b 0 = 1)
    (hqa : ∀ q ∈ qs, MvPolynomial.eval a q = 0) (hqb : ∀ q ∈ qs, MvPolynomial.eval b q = 0)
    (e : ℕ) : mix a b e ∈ loose qs e := by
  refine (mem_loose _ _ _).mpr ⟨-7/17, blend a b e, V2 0,
    blend_deg a b e, V2_natDeg _ _, ⟨?_, ?_⟩, mix_jets a b e⟩
  · intro q h
    rw [blendPhi _ _ _ _ (hq q h), hqa q h, hqb q h]
    simp
  · rw [blendPhi _ _ _ (MvPolynomial.X 0) (by simp), blendPhi _ _ _ 1 (by simp),
        MvPolynomial.eval_X, MvPolynomial.eval_X, ha, hb, map_one, map_one]
    push_cast
    ring

set_option maxHeartbeats 2400000 in
theorem diff_mem (qs : List (MvPolynomial (Fin (k+1)) ℤ)) (hq : ∀ q ∈ qs, q.totalDegree ≤ 2)
    (a b : Fin (k+1) → ℤ) (ha : a 0 = 0) (hb : b 0 = 1)
    (hqa : ∀ q ∈ qs, MvPolynomial.eval a q = 0) (hqb : ∀ q ∈ qs, MvPolynomial.eval b q = 0)
    (e : ℕ) (z : Fin (k+1) → ℤ) (hz : z 0 = (e:ℤ))
    (hqz : ∀ q ∈ qs, MvPolynomial.eval z q = 0) :
    Xn (k+1) z 0 - mix a b e ∈ Ap (more qs) := by
  obtain ⟨hx, hy⟩ := jets_x (k+1) z _ 0 (Xn_eq (k+1) z 0)
  obtain ⟨hl, hj⟩ := mix_jets a b e
  refine (mem_Ap _ _).mpr ⟨0, V1 z - blend a b e, 0,
    lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (V1_natDeg z) (blend_deg a b e)),
    by rw [natDegree_zero]; exact dd_pos _, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro q h
    simp only [more, List.mem_cons] at h
    rw [Phi_diff]
    rcases h with rfl | rfl | h
    · rw [phiV _ _ (by simp), blendPhi _ _ _ _ (by simp)]
      simp
    · rw [phiV _ _ (by simp), blendPhi _ _ _ _ (by simp),
          MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X, hz, ha, hb]
      push_cast
      ring
    · rw [phiV _ _ (hq q h), blendPhi _ _ _ _ (hq q h), hqa q h, hqb q h, hqz q h]
      simp
  · simp only [Psi, blend, V1, coeff_sub, coeff_add, coeff_C_mul, Mq_coeff0, Mq_coeff1,
      coeff_zero, ha, hb, hz]
    push_cast
    ring
  · rw [map_sub, hx, hl, ← map_sub, map_zero C]
    congr 1
    ring
  · rw [map_sub, hy, hj, sub_self, map_zero C, mul_zero, add_zero, map_zero]

end
end QER

namespace QER
open QCF
noncomputable section
variable {k : ℕ}

/- The actual ring contains the fixed part and the interpolating generator.
   The larger ring defined by the jet conditions bounds it from above. -/
set_option maxHeartbeats 2400000 in
private theorem restricted (qs : List (MvPolynomial (Fin (k+1)) ℤ))
    (hq : ∀ q ∈ qs, q.totalDegree ≤ 2)
    (a b : Fin (k+1) → ℤ) (ha : a 0 = 0) (hb : b 0 = 1)
    (hqa : ∀ q ∈ qs, MvPolynomial.eval a q = 0)
    (hqb : ∀ q ∈ qs, MvPolynomial.eval b q = 0) (e : ℕ) :
    let A := (Ap (more qs)).map (ioA (k+1)) ⊔ Algebra.adjoin ℤ {io (k+1) (mix a b e)}
    (∀ t : ℚ, algebraMap ℚ (RatFunc ℚ) t ∈ A ↔ ∃ z : ℤ, t = z) ∧
      ((∃ z : Fin (k+1) → ℤ, z 0 = (e:ℤ) ∧ ∀ q ∈ qs, MvPolynomial.eval z q = 0) ↔
        ∃ p : RatFunc ℚ × RatFunc ℚ, p.1 ∈ A ∧ p.2 ∈ A ∧ qq 0 p.1 p.2) := by
  intro A
  have hi : A ≤ (loose qs e).map (ioA (k+1)) := by
    apply sup_le
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := Subalgebra.mem_map.mp hw
      exact Subalgebra.mem_map.mpr ⟨u, included qs e hu, rfl⟩
    · apply Algebra.adjoin_le
      apply Set.singleton_subset_iff.mpr
      exact Subalgebra.mem_map.mpr ⟨_,mix_mem qs hq a b ha hb hqa hqb e,rfl⟩
  have hfix : (Ap (more qs)).map (ioA (k+1)) ≤ A := le_sup_left
  have hvar : Algebra.adjoin ℤ {io (k+1) (mix a b e)} ≤ A := le_sup_right
  constructor
  · intro t
    constructor
    · intro ht
      obtain ⟨w,_,hw⟩ := Subalgebra.mem_map.mp (hi ht)
      exact const_int (FA (k+1)) (FA_prim (k+1)) w t hw
    · rintro ⟨z,rfl⟩
      rw [map_intCast]
      exact intCast_mem A z
  · constructor
    · rintro ⟨z,hz,hqz⟩
      refine ⟨(io (k+1) (Xn (k+1) z 0),io (k+1) (Yn (k+1) z)),?_,?_,qq_pt (k+1) z 0⟩
      · have hdiff : io (k+1) (Xn (k+1) z 0 - mix a b e) ∈ A :=
          hfix (Subalgebra.mem_map.mpr ⟨_,diff_mem qs hq a b ha hb hqa hqb e z hz hqz,rfl⟩)
        have hm : io (k+1) (mix a b e) ∈ A :=
          hvar (Algebra.subset_adjoin (Set.mem_singleton _))
        have h := A.add_mem hdiff hm
        rw [map_sub,sub_add_cancel] at h
        exact h
      · exact hfix (Subalgebra.mem_map.mpr ⟨_,Yn_mem (k+1) (more qs) z,rfl⟩)
    · rintro ⟨⟨x,y⟩,hx,hy,h⟩
      change x ∈ A at hx
      change y ∈ A at hy
      obtain ⟨u,hu,rfl⟩ := Subalgebra.mem_map.mp (hi hx)
      obtain ⟨v,hv,rfl⟩ := Subalgebra.mem_map.mp (hi hy)
      exact backwards k qs hq e u v hu hv h

set_option maxHeartbeats 2400000 in
theorem effective : ∃ gen : Input → List Fr, Computable gen ∧ ∀ s,
    let A := Algebra.adjoin ℤ (frac '' ((gen s).toFinset : Set Fr))
    (∀ t : ℚ, algebraMap ℚ (RatFunc ℚ) t ∈ A ↔ ∃ z : ℤ, t = z) ∧
      ((∃ n, valid s n) ↔ ∃ p : RatFunc ℚ × RatFunc ℚ, p.1 ∈ A ∧ p.2 ∈ A ∧ qq 0 p.1 p.2) := by
  obtain ⟨j,m,qs,hj,hq,⟨a,ha,hqa⟩,⟨b,hb,hqb⟩,hs⟩ := represented
  obtain ⟨g,hg,hgA⟩ := produce ((Ap (more qs)).map (ioA (m+1))) ((Ap_fg _).map _)
    (io (m+1) (Xn (m+1) a 0)) (io (m+1) (Xn (m+1) b 0 - Xn (m+1) a 0))
  refine ⟨g ∘ j,hg.comp hj,?_⟩
  intro s
  have hm : io (m+1) (mix a b (j s)) =
      io (m+1) (Xn (m+1) a 0) + (j s:RatFunc ℚ)*io (m+1) (Xn (m+1) b 0 - Xn (m+1) a 0) := by
    rw [mix,map_add,map_mul,map_natCast]
  rw [Function.comp_apply, hgA, ← hm, hs s]
  exact restricted qs hq a b ha hb hqa hqb (j s)

end
end QER

set_option maxHeartbeats 2400000 in
theorem Conjectures.CenterManuscripts.QuinticEffectiveReduction : (by
  classical
  exact let q := fun (e : ℕ) (x y : RatFunc ℚ) => let U : Polynomial (RatFunc ℚ) := Polynomial.X; Polynomial.resultant ((U-1)^3*(U-2)^2-Polynomial.C (14+17*y)*U) ((U-1)^2*(U-2)*(1+Polynomial.C (17*(e : RatFunc ℚ))*(U-1))-Polynomial.C (7+17*x)*U) = 0; let val := fun a : List ℤ => a.foldr (fun z t => (z : RatFunc ℚ) + RatFunc.X*t) 0; let frac := fun a : List ℤ × List ℤ => val a.1 / val a.2; let pair := fun a : (List ℤ × List ℤ) × (List ℤ × List ℤ) => (frac a.1, frac a.2); let valid := fun (s : ℕ × List (List (ℤ × List ℕ))) (n : List ℤ) => n.length = s.1 ∧ ∀ g ∈ s.2, (g.map (fun a => a.1 * ((List.range s.1).map (fun i => (n[i]?.getD 0)^(a.2[i]?.getD 0))).prod)).sum = 0; ∃ gen : (ℕ × List (List (ℤ × List ℕ))) → List (List ℤ × List ℤ), Computable gen ∧ ∀ s, let A := Algebra.adjoin ℤ (frac '' ((gen s).toFinset : Set (List ℤ × List ℤ))); let ok := fun p : RatFunc ℚ × RatFunc ℚ => p.1 ∈ A ∧ p.2 ∈ A ∧ q 0 p.1 p.2; (∀ t : ℚ, algebraMap ℚ (RatFunc ℚ) t ∈ A ↔ ∃ z : ℤ, t = z) ∧ ((∃ n, valid s n) ↔ ∃ p, ok p)) := by
  exact QER.effective
