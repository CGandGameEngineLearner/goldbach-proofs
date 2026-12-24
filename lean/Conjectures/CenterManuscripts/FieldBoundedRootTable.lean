import Mathlib
import Conjectures.CenterManuscripts.FieldSystemVerification

/- A finite search using integral traces in the power basis.
The polynomial arithmetic and computability lemmas are from the verified
Goldbach module FieldSystemVerification, Apache-2.0.
-/

section
open FieldSysCommon Polynomial Algebra
open scoped NNReal
namespace RootC
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def Hit (N : ℕ) (x : K) (f : ℤ[X]) : Prop :=
  f ≠ 0 ∧ (∀ j, (f.coeff j).natAbs ≤ N) ∧ aeval x f = 0

def Small (z : K) (B : ℕ) : Prop :=
  IsIntegral ℤ z ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ ≤ (B : ℝ)

variable {N : ℕ} {x : K} {f : ℤ[X]}

theorem root_norm (h : Hit N x f) (σ : K →ₐ[ℚ] ℂ) :
    ‖σ x‖ ≤ ((N+1 : ℕ) : ℝ) := by
  let p := f.map (algebraMap ℤ ℂ)
  have hj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff hj).mpr h.1
  have hr : p.IsRoot (σ x) := by
    unfold p
    rw [IsRoot.def, eval_map, ← aeval_def]
    change aeval ((σ.restrictScalars ℤ) x) f = 0
    rw [aeval_algHom_apply, h.2.2, map_zero]
  have hu : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ (N : ℝ≥0) := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    simp only [p, coeff_map, NNReal.coe_natCast, coe_nnNorm]
    change ‖(f.coeff i : ℂ)‖ ≤ (N : ℝ)
    rw [Complex.norm_intCast]
    exact_mod_cast (show |f.coeff i| ≤ (N:ℤ) by simpa using (Int.ofNat_le.mpr (h.2.1 i)))
  have hl : 1 ≤ ‖p.leadingCoeff‖₊ := by
    have hn : 1 ≤ f.leadingCoeff.natAbs := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr h.1)
    apply NNReal.coe_le_coe.mp
    unfold p
    rw [leadingCoeff_map_of_injective hj, NNReal.coe_one, coe_nnNorm]
    change (1:ℝ) ≤ ‖(f.leadingCoeff:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast (show (1:ℤ) ≤ |f.leadingCoeff| by simpa using (Int.ofNat_le.mpr hn))
  have hcb : ‖σ x‖₊ ≤ (N:ℝ≥0) + 1 :=
    (hr.norm_lt_cauchyBound hp).le.trans (add_le_add_left
       ((div_le_self (by positivity) hl).trans hu) _)
  simpa using (NNReal.coe_le_coe.mpr hcb)


theorem Small.mul {B C : ℕ} {z y : K} (hz : Small z B) (hy : Small y C) :
    Small (z*y) (B*C) := by
  refine ⟨hz.1.mul hy.1, fun σ => ?_⟩
  rw [map_mul, norm_mul, Nat.cast_mul]
  exact mul_le_mul (hz.2 σ) (hy.2 σ) (norm_nonneg _) (by positivity)

theorem power_small (h : Hit N x f) {i d : ℕ} (hi : i ≤ d) :
    Small ((f.leadingCoeff:K)^d * x^i) ((N+1)^d * (N+1)^d) := by
  have hI := isIntegral_leadingCoeff_smul f x h.2.2
  rw [zsmul_eq_mul] at hI
  constructor
  · have hz : IsIntegral ℤ (f.leadingCoeff:K) := isIntegral_algebraMap
    have ht := (hz.pow (d-i)).mul (hI.pow i)
    rwa [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi] at ht
  intro σ
  rw [map_mul, map_pow, map_pow, map_intCast, norm_mul, norm_pow, norm_pow, Complex.norm_intCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have hL : |(f.leadingCoeff:ℝ)| ≤ (N:ℝ)+1 := by
    have hl : |f.leadingCoeff| ≤ (N:ℤ) := by simpa using Int.ofNat_le.mpr (h.2.1 f.natDegree)
    exact le_trans (by exact_mod_cast hl : |(f.leadingCoeff:ℝ)| ≤ (N:ℝ)) (by linarith)
  have hx : ‖σ x‖ ≤ (N:ℝ)+1 := by simpa using root_norm h σ
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hL d)
    ((pow_le_pow_left₀ (norm_nonneg _) hx i).trans (pow_le_pow_right₀ (by simp) hi))
    (by positivity) (by positivity)

def Box (B : ℕ) (q : ℚ) : Prop := ∃ m : ℤ, (m:ℚ) = q ∧ |m| ≤ (B:ℤ)

theorem small_trace {B D : ℕ} {z : K} (hz : Small z B) (hd : Module.finrank ℚ K ≤ D) :
    Box (D*B) (Algebra.trace ℚ K z) := by
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L:=ℚ) hz.1)
  refine ⟨m,hm,?_⟩
  have he : (m:ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ z := by
    rw [← trace_eq_sum_embeddings ℂ, ← hm]; simp
  have hb : |(m:ℝ)| ≤ (D:ℝ)*B := by
    rw [← Complex.norm_intCast, he]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => hz.2 σ).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
    gcongr
  exact_mod_cast hb
end
end RootC
end

section
open Matrix
namespace RootC
def cap (D B : ℕ) : ℕ := D^D * (B+1)^D

theorem det_box {d D B : ℕ} (hd : d ≤ D) (M : Matrix (Fin d) (Fin d) ℚ)
    (h : ∀ i j, Box B (M i j)) : Box (cap D B) M.det := by
  classical
  choose f hf hf' using h
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of f
  have e : (Int.castRingHom ℚ).mapMatrix A = M := by
    ext i j; exact hf i j
  refine ⟨A.det,?_,?_⟩
  · change (Int.castRingHom ℚ) A.det = _
    rw [RingHom.map_det,e]
  rw [det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (σ : Equiv.Perm (Fin d)) :
      |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i| ≤ ((B+1:ℕ):ℤ)^D := by
    rw [abs_mul, Finset.abs_prod]
    have hu : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [hu,one_mul]
    calc
      _ ≤ ∏ _i : Fin d, ((B+1:ℕ):ℤ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro i _
        exact (hf' (σ i) i).trans (by omega)
      _ = ((B+1:ℕ):ℤ)^d := by simp
      _ ≤ _ := pow_le_pow_right₀ (by omega) hd
  refine (Finset.sum_le_sum (fun σ _ => hh σ)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hc : d.factorial ≤ D ^ D := (Nat.factorial_le hd).trans (Nat.factorial_le_pow D)
  unfold cap
  exact_mod_cast Nat.mul_le_mul_right ((B+1)^D) hc

def Ratio (N : ℕ) (q : ℚ) : Prop :=
  ∃ i j : ℤ, |i| ≤ (N:ℤ) ∧ |j| ≤ (N:ℤ) ∧ q = (i:ℚ)/(j:ℚ)

theorem solve_box {d D B : ℕ} (hd : d ≤ D) (M : Matrix (Fin d) (Fin d) ℚ)
    (v : Fin d → ℚ) (hn : M.det ≠ 0)
    (h : ∀ i j, Box B (M i j)) (hb : ∀ i, Box B ((M *ᵥ v) i)) (i : Fin d) :
    Ratio (cap D B) (v i) := by
  obtain ⟨b,eb,hb'⟩ := det_box hd M h
  obtain ⟨a,ea,ha'⟩ := det_box hd (M.updateCol i (M *ᵥ v)) (fun j k => by
    rw [Matrix.updateCol_apply]; split
    · exact hb j
    · exact h j k)
  refine ⟨a,b,ha',hb',?_⟩
  rw [ea,eb,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  exact (mul_div_cancel_left₀ _ hn).symm
end RootC
end

section
open FieldSysCommon Polynomial Algebra
open scoped NNReal
namespace RootC
noncomputable section
variable {K : Type} [Field K] [NumberField K]

open Matrix
def lim (N D : ℕ) := ((N+1)^D * (N+1)^D) * ((N+1)^D * (N+1)^D)
def height (N D : ℕ) := cap D (D * (lim N D * lim N D))

theorem vals (a : K) {d : ℕ} (u : Fin d → ℚ) :
    val a (List.ofFn u) = ∑ i : Fin d, algebraMap ℚ K (u i) * a^(i:ℕ) := by
  induction d with
  | zero => simp [val, pol]
  | succ d ih =>
    rw [List.ofFn_succ, val_cons, ih, Fin.sum_univ_succ, Finset.sum_mul]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]

theorem coord_box (a x : K) (p : PowerBasis ℚ K) (hg : p.gen = a)
    {N D : ℕ} (hd : p.dim ≤ D) (hD : 1 ≤ D) {f g : ℤ[X]}
    (hf : Hit N a f) (hg' : Hit N x g) :
    ∀ i, Ratio (height N D) (p.basis.equivFun x i) := by
  classical
  let c : ℚ := (f.leadingCoeff:ℚ)^D * (g.leadingCoeff:ℚ)^D
  have cn : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast leadingCoeff_ne_zero.mpr hf.1))
      (pow_ne_zero _ (by exact_mod_cast leadingCoeff_ne_zero.mpr hg'.1))
  have hb (i : Fin p.dim) : Small ((algebraMap ℚ K c) * p.basis i) (lim N D) := by
    have h := (power_small hf (i:=i.val) (d:=D) (by omega)).mul
      (power_small hg' (i:=0) (d:=D) (Nat.zero_le _))
    rw [p.basis_eq_pow, hg]
    simp only [c, map_mul, map_pow, map_intCast]
    convert h using 1
    · ring
    · rfl
  have hx : Small ((algebraMap ℚ K c) * x) (lim N D) := by
    have h := (power_small hf (i:=0) (d:=D) (Nat.zero_le _)).mul
      (power_small hg' (i:=1) (d:=D) hD)
    simp only [c, map_mul, map_pow, map_intCast]
    convert h using 1
    · ring
    · rfl
  have hfD : Module.finrank ℚ K ≤ D := by
    rw [Module.finrank_eq_card_basis p.basis, Fintype.card_fin]; exact hd
  have tr {z y : K} (h₁ : Small ((algebraMap ℚ K c)*z) (lim N D))
      (h₂ : Small ((algebraMap ℚ K c)*y) (lim N D)) :
      Box (D * (lim N D * lim N D)) ((c*c) * Algebra.trace ℚ K (z*y)) := by
    have ht := small_trace (h₁.mul h₂) hfD
    rw [mul_mul_mul_comm, ← map_mul, ← Algebra.smul_def, map_smul, smul_eq_mul] at ht
    exact ht
  let M := (c*c) • Algebra.traceMatrix ℚ p.basis
  have hn : M.det ≠ 0 := by
    unfold M
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero cn cn))
      (Algebra.discr_not_zero_of_basis ℚ p.basis)
  refine solve_box hd M (p.basis.equivFun x) hn ?_ ?_
  · intro i j
    exact tr (hb i) (hb j)
  · intro i
    unfold M
    rw [Matrix.smul_mulVec, Algebra.traceMatrix_of_basis_mulVec, Pi.smul_apply, smul_eq_mul]
    exact tr hx (hb i)

theorem bounded_repr (a x : K) (l : A)
    (hm : minpoly ℚ a = pol l) (ht : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    {N : ℕ} {f g : ℤ[X]} (hf : Hit N a f) (hg : Hit N x g) :
    ∃ w : A, w.length ≤ l.length ∧ (∀ q ∈ w, Ratio (height N l.length) q) ∧ val a w = x := by
  let ha : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  let p := PowerBasis.ofAdjoinEqTop ha ht
  have hpa : p.gen = a := PowerBasis.ofAdjoinEqTop_gen ha ht
  have hd : p.dim < l.length := by
    unfold p
    rw [PowerBasis.ofAdjoinEqTop_dim, hm]
    apply (natDegree_lt_iff_degree_lt (by rw [← hm]; exact minpoly.ne_zero ha)).mpr
    exact pol_degree_lt l
  refine ⟨List.ofFn (p.basis.equivFun x), by simpa using hd.le, ?_, ?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact coord_box a x p hpa hd.le (by omega) hf hg i
  · rw [vals]
    convert p.basis.sum_equivFun x using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [p.basis_eq_pow, hpa, Algebra.smul_def]
end
end RootC
end

section
open FieldSysCommon Polynomial
open scoped NNReal
namespace RootC
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def iz : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + iz cs * X

theorem coeff_iz (w : List ℤ) (i : ℕ) : (iz w).coeff i = w.getD i 0 := by
  induction w generalizing i with
  | nil => simp [iz]
  | cons a l ih => rw [iz,coeff_add,coeff_C]; cases i <;> simp [ih]

theorem support_iz (w : List ℤ) {n : ℕ} (hw : w.length ≤ n+1) :
    (iz w).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [coeff_iz]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show w.length ≤ m by omega)]

theorem small_iz {w : List ℤ} {n : ℕ} (h : ∀ i ∈ w, |i| ≤ (n:ℤ)) (j : ℕ) :
    ((iz w).coeff j).natAbs ≤ n := by
  rw [coeff_iz, List.getD_eq_getElem?_getD]
  by_cases hj : j < w.length
  · simp only [List.getElem?_eq_getElem hj, Option.getD_some]
    have v := h w[j] (List.getElem_mem hj)
    exact Int.ofNat_le.mp (by simpa using v)
  · simp [List.getElem?_eq_none (le_of_not_gt hj)]

theorem all_iz (p : ℤ[X]) : ∃ w : List ℤ, iz w = p ∧ w.length = p.natDegree+1 ∧
    ∀ j ∈ w, ∃ i, j = p.coeff i := by
  let w := List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i.val)
  refine ⟨w,?_, by simp [w], ?_⟩
  · ext i
    rw [coeff_iz, List.getD_eq_getElem?_getD]
    by_cases hi : i < p.natDegree+1
    · rw [List.getElem?_eq_getElem (by simpa only [w,List.length_ofFn] using hi)]
      simp only [w,Option.getD_some,List.getElem_ofFn]
    · rw [List.getElem?_eq_none (by simp [w]; omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      rfl
  · intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨i.val,rfl⟩

def nz (w : List ℤ) : Bool := w.any (fun x => decide (x ≠ 0))

theorem nz_iff (w : List ℤ) : nz w = true ↔ iz w ≠ 0 := by
  rw [nz,List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hne⟩ heq
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hj
    have eq := coeff_iz w i
    rw [heq] at eq
    simp [List.getD_eq_getElem?_getD,hi] at eq
    exact hne eq.symm
  · intro hn
    by_contra! h
    apply hn
    ext j
    rw [coeff_iz, coeff_zero, List.getD_eq_getElem?_getD]
    by_cases h' : j < w.length
    · simp [h',h w[j] (List.getElem_mem h')]
    · simp [List.getElem?_eq_none (le_of_not_gt h')]

def evalI (x : A) (w : List ℤ) : A :=
  w.foldr (fun (z : ℤ) v => addA [(z:ℚ)] (mulA v x)) []

theorem evalI_spec (a : K) (x : A) (w : List ℤ) :
    val a (evalI x w) = aeval (val a x) (iz w) := by
  induction w with
  | nil => simp [val,pol,evalI,iz]
  | cons z w ih =>
    change val a (addA [(z:ℚ)] (mulA (evalI x w) x)) = _
    rw [val_addA, val_mulA, ih, val_cons, iz, map_add, map_mul, aeval_X, aeval_C]
    simp [show val a [] = 0 by simp [val,pol]]

def test (l x : A) (w : List ℤ) := nz w && isZeroA l (evalI x w)
theorem test_spec (a : K) {l : A} (hl : minpoly ℚ a = pol l) (x : A) (w : List ℤ) :
    test l x w = true ↔ iz w ≠ 0 ∧ aeval (val a x) (iz w) = 0 := by
  rw [test,Bool.and_eq_true,nz_iff,isZeroA_iff a hl,evalI_spec]
end
end RootC
end

section
namespace RootC
open FieldSysCommon Computable
variable {U V : Type} [Primcodable U] [Primcodable V]

def words (L : List U) (n : ℕ) : List (List U) :=
  Nat.rec [[]] (fun _ w => [] :: L.flatMap (fun u => w.map (fun v => u :: v))) n

omit [Primcodable U] in
theorem words_iff (L : List U) (n : ℕ) (w : List U) :
    w ∈ words L n ↔ w.length ≤ n ∧ ∀ j ∈ w, j ∈ L := by
  induction n generalizing w with
  | zero => simp [words]; cases w <;> simp
  | succ n ih =>
    change w ∈ [] :: L.flatMap (fun u => (words L n).map (fun v => u :: v)) ↔ _
    cases w with
    | nil => simp
    | cons a w =>
      simp [ih]
      tauto

theorem wordsP : Primrec₂ (@words U) := by
  have h : Primrec₂ (fun (L : List U) (p : ℕ × List (List U)) =>
      [] :: L.flatMap (fun u => p.2.map (fun v => u :: v))) := by
    exact (Primrec.list_cons.comp (Primrec.const []) (Primrec.list_flatMap Primrec.fst
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)).to₂
  exact Primrec.nat_rec (Primrec.const [[]]) h

def ints (n : ℕ) : List ℤ := (List.range (n+n+1)).map (fun (i:ℕ) => (i:ℤ) + -(n:ℤ))

theorem ints_iff (n : ℕ) (z : ℤ) : z ∈ ints n ↔ |z| ≤ (n:ℤ) := by
  simp only [ints, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h; exact ⟨(z+n).toNat,by omega,by omega⟩

theorem intsP : Primrec ints :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.id Primrec.id) (Primrec.const 1)))
    (primrec_int_add.comp (primrec_int_ofNat.comp Primrec.snd)
      (primrec_int_neg.comp (primrec_int_ofNat.comp Primrec.fst))).to₂

theorem castP : Primrec (fun z : ℤ => (z:ℚ)) := by
  apply (primrec_mkRatSafe.comp (Primrec.id.pair (Primrec.const 1))).of_eq
  intro z
  simpa using mkRatSafe_eq_div (p:=(z,1)) (by simp)

theorem quotC : Computable₂ (fun i j : ℤ => (i:ℚ)/(j:ℚ)) := by
  let ok := fun (t : ℤ × ℤ) (q : ℚ) => bif decide (t.2 = 0) then decide (q = 0)
    else decide (q * (t.2:ℚ) = (t.1:ℚ))
  have h : Computable₂ ok :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp (snd.comp fst) (const 0))
      (Primrec.eq.decide.to_comp.comp snd (const 0))
      (Primrec.eq.decide.to_comp.comp
        (qmul.comp snd (castP.to_comp.comp (snd.comp fst))) (castP.to_comp.comp (fst.comp fst)))).to₂
  have he (t : ℤ × ℤ) (q : ℚ) : ok t q = true ↔ q = (t.1:ℚ)/(t.2:ℚ) := by
    by_cases hz : t.2 = 0
    · simp [ok,hz]
    · simp [ok,hz,eq_div_iff (by exact_mod_cast hz : (t.2:ℚ) ≠ 0)]
  obtain ⟨s,c,hs⟩ := search h
  change Computable (fun t : ℤ × ℤ => (t.1:ℚ)/(t.2:ℚ))
  refine c.of_eq_tot ?_
  intro t
  obtain ⟨q,hq,ho⟩ := hs t ⟨_,(he t _).mpr rfl⟩
  exact (he t q |>.mp ho) ▸ hq

def ratios (n : ℕ) := (ints n).flatMap (fun (i:ℤ) => (ints n).map (fun (j:ℤ) => (i:ℚ)/(j:ℚ)))

theorem ratiosC : Computable ratios := by
  have h : Computable₂ (fun (n : ℕ) (i : ℤ) => (ints n).map (fun (j:ℤ) => (i:ℚ)/(j:ℚ))) :=
    (mapC (intsP.to_comp.comp fst) (quotC.comp (snd.comp fst) snd).to₂).to₂
  apply (Primrec.list_flatten.to_comp.comp (mapC intsP.to_comp h)).of_eq
  intro n
  simp [ratios, List.flatMap_def]

theorem ratios_iff (n : ℕ) (q : ℚ) : q ∈ ratios n ↔ Ratio n q := by
  simp only [ratios,List.mem_flatMap,List.mem_map,ints_iff,Ratio]
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩; exact ⟨i,j,hi,hj,rfl⟩
  · rintro ⟨i,j,hi,hj,rfl⟩; exact ⟨i,hi,j,hj,rfl⟩

theorem powP : Primrec₂ (fun a b : ℕ => a^b) := by
  have h : Primrec₂ (fun (a : ℕ) (p : ℕ × ℕ) => p.2 * a) :=
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  apply (Primrec.nat_rec (Primrec.const 1) h).of_eq
  intro a b
  induction b with
  | zero => simp
  | succ b ih => simp [pow_succ, ih]

theorem heightP : Primrec₂ height := by
  have h : Primrec (fun t : ℕ × ℕ => (t.1+1)^t.2) :=
    powP.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd
  have g := Primrec.nat_mul.comp h h
  have w := Primrec.nat_mul.comp g g
  have u := Primrec.nat_mul.comp Primrec.snd (Primrec.nat_mul.comp w w)
  exact (Primrec.nat_mul.comp (powP.comp Primrec.snd Primrec.snd)
    (powP.comp (Primrec.nat_add.comp u (Primrec.const 1)) Primrec.snd)).to₂

end RootC
end

section
namespace RootC
open FieldSysCommon Computable Polynomial
variable {U V : Type} [Primcodable U] [Primcodable V]

theorem dedupP [DecidableEq U] : Primrec (@List.dedup U _) := by
  let step := fun (_ : List U) (t : U × List U) =>
    bif t.2.any (fun x => decide (x=t.1)) then t.2 else t.1::t.2
  have h : Primrec₂ step :=
    (Primrec.cond (Primrec.list_any (Primrec.snd.comp Primrec.snd)
      (Primrec.eq.decide.comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂)
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  apply (Primrec.list_foldr Primrec.id (Primrec.const []) h).of_eq
  intro w
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [id_eq,List.foldr_cons,step] at *
    rw [ih,List.dedup_cons]
    by_cases ha : a ∈ w <;> simp [ha]

theorem filterC [Inhabited V] {l : U → List V} {p : U → V → Bool}
    (cl : Computable l) (cp : Computable₂ p) :
    Computable (fun t => (l t).filter (p t)) := by
  let step := fun u (s : V × List V) => bif p u s.1 then s.1 :: s.2 else s.2
  have h : Computable₂ step :=
    (Computable.cond (cp.comp fst (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)).to₂
  apply (foldC cl (const []) h).of_eq
  intro t
  induction l t with
  | nil => rfl
  | cons a v ih => rw [List.foldr_cons,ih]; cases hp : p t a <;> simp [step, hp]

theorem nzP : Primrec nz := by
  have he : Primrec (fun z : ℤ => decide (z ≠ 0)) := by
    exact (Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide
  exact Primrec.list_any Primrec.id (he.comp Primrec.snd).to₂

theorem intRatP : Primrec (fun z : ℤ => (z:ℚ)) := by
  apply (primrec_mkRatSafe.comp (Primrec.id.pair (Primrec.const 1))).of_eq
  intro z
  simpa using mkRatSafe_eq_div (p:=(z,1)) (by simp)

theorem evalIC : Computable₂ evalI := by
  let step := fun (t : A × List ℤ) (s : ℤ × A) => addA [(s.1:ℚ)] (mulA s.2 t.1)
  have h : Computable₂ step :=
    (addAC.comp (list_cons.comp (intRatP.to_comp.comp (fst.comp snd)) (const []))
      (mulAC.comp (snd.comp snd) (fst.comp fst))).to₂
  exact (foldC snd (const []) h).to₂

theorem testC : Computable (fun t : A × A × List ℤ => test t.1 t.2.1 t.2.2) :=
  Primrec.and.to_comp.comp (nzP.to_comp.comp (snd.comp snd))
    (isZeroAC.comp fst (evalIC.comp (fst.comp snd) (snd.comp snd)))

def generator (l : A) (w : List ℤ) := test l [0,1] w

theorem generatorC : Computable₂ generator :=
  (testC.comp (fst.pair ((const [0,1]).pair snd))).to₂

variable {K : Type} [Field K] [NumberField K] (a : K) {l : A}
theorem generator_spec (hl : minpoly ℚ a = pol l) (w : List ℤ) :
    generator l w = true ↔ iz w ≠ 0 ∧ aeval a (iz w) = 0 := by
  rw [generator,test_spec a hl,show val a [0,1] = a by
    simp [val_cons,show val a [] = 0 by simp [val,pol]]]

theorem generator_exists (hl : minpoly ℚ a = pol l) :
    ∃ w, generator l w = true := by
  have ha : IsAlgebraic ℚ a := Algebra.IsAlgebraic.isAlgebraic a
  obtain ⟨p,hp,he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr ha
  obtain ⟨w,rfl,-,-⟩ := all_iz p
  exact ⟨w,(generator_spec a hl w).mpr ⟨hp,he⟩⟩

def size (w : List ℤ) := (w.map Int.natAbs).sum
theorem sizeP : Primrec size :=
  Primrec.list_sum (Primrec.list_map Primrec.id (primrec_int_natAbs.comp Primrec.snd).to₂)

theorem gen_hit (hl : minpoly ℚ a = pol l) {w : List ℤ} (hw : generator l w = true)
    (n : ℕ) : Hit (n+size w) a (iz w) := by
  obtain ⟨hp,he⟩ := (generator_spec a hl w).mp hw
  refine ⟨hp,small_iz ?_,he⟩
  intro i hi
  have hy : i.natAbs ≤ size w := List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have hz : |i| ≤ (size w:ℤ) := by simpa using Int.ofNat_le.mpr hy
  omega
end RootC
end

section
namespace RootC
open FieldSysCommon Computable Polynomial
variable {K : Type} [Field K] [NumberField K] (a : K) {l : A}

def roots (x : K) (n : ℕ) : Prop :=
  ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ n ∧ (∀ j, (f.coeff j).natAbs ≤ n) ∧ aeval x f = 0

def passes (l : A) (n : ℕ) (x : A) : Bool :=
  (words (ints n) (n+1)).any (test l x)

theorem passes_spec (hl : minpoly ℚ a = pol l) (n : ℕ) (x : A) :
    passes l n x = true ↔ roots (val a x) n := by
  rw [passes,List.any_eq_true]
  constructor
  · rintro ⟨w,hw,ht⟩
    obtain ⟨hlen,hcoef⟩ := (words_iff _ _ _).mp hw
    obtain ⟨hne,he⟩ := (test_spec a hl x w).mp ht
    exact ⟨iz w,hne,support_iz w hlen, small_iz (fun j hj => (ints_iff n j).mp (hcoef j hj)),he⟩
  · rintro ⟨f,hne,hd,hb,he⟩
    obtain ⟨w,hw,hlen,hcoef⟩ := all_iz f
    refine ⟨w,(words_iff _ _ _).mpr ⟨by omega,?_⟩,(test_spec a hl x w).mpr (by rw [hw];exact ⟨hne,he⟩)⟩
    intro j hj
    obtain ⟨i,rfl⟩ := hcoef j hj
    exact (ints_iff _ _).mpr (by simpa using Int.ofNat_le.mpr (hb i))

theorem passesC : Computable (fun p : A × ℕ × A => passes p.1 p.2.1 p.2.2) := by
  have hn : Computable (fun p : A × ℕ × A => p.2.1) := fst.comp snd
  exact anyC (wordsP.to_comp.comp (intsP.to_comp.comp hn)
    (Primrec.nat_add.to_comp.comp hn (const 1)))
    (testC.comp ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair snd))).to₂

def table (t : A × ℕ) (w : List ℤ) : List A :=
  let l := t.1
  let n := t.2
  let vs := words (ratios (height (n + size w) l.length)) l.length
  ((vs.filter (passes l n)).map (fun v => canon (l,v))).dedup

theorem tableC : Computable₂ table := by
  let U := (A × ℕ) × List ℤ
  have hl : Computable (fun p : U => p.1.1) := fst.comp fst
  have hn : Computable (fun p : U => p.1.2) := snd.comp fst
  have hd := list_length.comp hl
  have hb := heightP.to_comp.comp (Primrec.nat_add.to_comp.comp hn (sizeP.to_comp.comp snd)) hd
  have cv := wordsP.to_comp.comp (ratiosC.comp hb) hd
  have cg : Computable₂ (fun (p : U) (x : A) => passes p.1.1 p.1.2 x) :=
    (passesC.comp ((hl.comp fst).pair ((hn.comp fst).pair snd))).to₂
  exact (dedupP.to_comp.comp (mapC (filterC cv cg)
    (canonC.comp ((hl.comp fst).pair snd)).to₂)).to₂

theorem table_spec (hl : minpoly ℚ a = pol l)
    (ht : Algebra.adjoin ℚ ({a} : Set K) = ⊤) {w : List ℤ} (hw : generator l w = true)
    (n : ℕ) : ((table (l,n) w).map (val a)).Nodup ∧
    ∀ x : K, x ∈ (table (l,n) w).map (val a) ↔ roots x n := by
  let vs := words (ratios (height (n + size w) l.length)) l.length
  let us := vs.filter (passes l n)
  change ((us.map (fun v => canon (l,v))).dedup.map (val a)).Nodup ∧
    ∀ x : K, x ∈ (us.map (fun v => canon (l,v))).dedup.map (val a) ↔ roots x n
  constructor
  · apply List.Nodup.map_on _ (List.nodup_dedup _)
    intro x hx y hy hxy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hy)
    rw [(canon_spec a hl u).1, (canon_spec a hl v).1] at hxy
    exact (canon_eq_iff a hl u v).mpr hxy
  · intro x
    constructor
    · intro hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hq)
      rw [(canon_spec a hl u).1]
      exact (passes_spec a hl n u).mp (List.mem_filter.mp hu).2
    · rintro ⟨f,hne,hd,hb,he⟩
      have hg : Hit (n+size w) x f :=
        ⟨hne,fun j => (hb j).trans (Nat.le_add_right _ _),he⟩
      obtain ⟨v,hv,hr,heq⟩ := bounded_repr a x l hl ht (gen_hit a hl hw n) hg
      have hv' : v ∈ vs :=
        (words_iff _ _ _).mpr ⟨hv,fun q hq => (ratios_iff _ _).mpr (hr q hq)⟩
      have hp : passes l n v = true := (passes_spec a hl n v).mpr
        (by rw [heq]; exact ⟨f,hne,hd,hb,he⟩)
      exact List.mem_map.mpr ⟨_,List.mem_dedup.mpr (List.mem_map.mpr
        ⟨v,List.mem_filter.mpr ⟨hv',hp⟩,rfl⟩),(canon_spec a hl v).1.trans heq⟩

end RootC
end

theorem Conjectures.CenterManuscripts.FieldBoundedRootTable : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let roots := fun {K : Type} [Field K] [NumberField K] (x : K) (n : ℕ) => ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ n ∧ (∀ j, (f.coeff j).natAbs ≤ n) ∧ Polynomial.aeval x f = 0; ∃ F : A × ℕ →. List A, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ n : ℕ, ∃ w ∈ F (l,n), (w.map (val a)).Nodup ∧ ∀ x : K, (x ∈ w.map (val a) ↔ roots x n)) := by
  intro A P pol valid val Z roots
  obtain ⟨s,cs,hs⟩ := FieldSysCommon.search (U := List ℚ) (V := List ℤ) (test := RootC.generator) RootC.generatorC
  refine ⟨fun t => (s t.1).map (RootC.table t), (cs.comp Computable.fst).map RootC.tableC, ?_⟩
  intro K _ _ a l hl n
  obtain ⟨w,hw,hg⟩ := hs l (RootC.generator_exists a hl.1)
  exact ⟨RootC.table (l,n) w, Part.mem_map _ hw, RootC.table_spec a hl.1 hl.2 hg n⟩
