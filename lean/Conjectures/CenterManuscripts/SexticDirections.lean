import Mathlib
import Conjectures.CenterManuscripts.SexticFieldNormalization

/- The resultant, parameter conditions and branch method are due to Taoyu Zhu,
Plane quintics over a fixed ring of functions, Hexagon 2612.06963v1, sections 2-4,
https://hexagonmath.org/2612.06963v1 (CC BY 4.0, research draft).
This extension of the approved SexticFieldNormalization development constructs
a common character, two derivations and one pencil with a universal spectrum. -/

/-!
A fixed pencil of integral orders on one rational function field.
All the program data are in the slope, never in the coefficients of the curve.
The two marked input wires are distinguished by their first nonzero linear readings.
-/

noncomputable section
namespace SlopeSpectrum

open SexticDescent QuinticUniformConductor

/-- Parameter zero calibrates every natural direction. At other parameters
the two halves of a label store a program and its first argument. -/
def traceSet (e j : ℕ) : Prop :=
  DprmCore.haltSet (Nat.pair
    (if e = 0 then Encodable.encode Nat.Partrec.Code.zero else j.unpair.1)
    (Nat.pair j.unpair.2 (e-1)))

lemma calibration (j : ℕ) : traceSet 0 j := by
  simp [traceSet,DprmCore.haltSet,Nat.Partrec.Code.eval]
  exact trivial

lemma trace_re : REPred (fun w : Fin 2 → ℕ => traceSet (w 0) (w 1)) := by
  have lookup (i : Fin 2) : Primrec fun w : Fin 2 → ℕ => w i :=
    Primrec.fin_app.comp Primrec.id (Primrec.const i)
  have dec := Primrec.unpair.comp (lookup 1)
  exact DprmCore.haltSet_re.comp (Primrec₂.natPair.comp
    (Primrec.ite (Primrec.eq.comp (lookup 0) (Primrec.const 0))
      (Primrec.const (Encodable.encode Nat.Partrec.Code.zero)) (Primrec.fst.comp dec))
    (Primrec₂.natPair.comp (Primrec.snd.comp dec) (Primrec.nat_sub.comp (lookup 0)
      (Primrec.const 1)))).to_comp

theorem universal (W : ℕ → Prop) (hW : REPred W) :
    ∃ i : ℕ, ∀ n e : ℕ, W (Nat.pair n e) ↔ traceSet (e+1) (Nat.pair i n) := by
  obtain ⟨c,hc⟩ := DprmCore.rePred_code hW
  refine ⟨Encodable.encode c,fun n e => ?_⟩
  simpa [traceSet,Nat.unpair_pair] using (hc (Nat.pair n e)).trans
    (DprmCore.haltSet_pair c _).symm

section Quadratic

open MvPolynomial

def Labeled (m : ℕ) (i : Fin (m+1)) (S : Finset (MvPolynomial (Fin (m+1)) ℤ)) : Prop :=
  (∀ g ∈ S, g.totalDegree ≤ 2) ∧
  (∀ x : Fin (m+1) → ℤ, (∀ g ∈ S, eval x g = 0) → 0 ≤ x i) ∧
  ∀ e j : ℕ, traceSet e j ↔
    ∃ x : Fin (m+1) → ℤ, x 0 = e ∧ x i = j ∧ ∀ g ∈ S, eval x g = 0

/-- Enforce the sign of the label even for solutions supplied with no label.
This is essential for exact exclusion of non-natural directions. -/
theorem labeled : ∃ m i S, Labeled m i S := by
  classical
  obtain ⟨n,Q,hd,h⟩ := DprmCore.dprm_quad' 2 _ trace_re
  let m := n + 4 + 1
  let j : Fin (m+1) := (0 : Fin m).succ
  let v := fun k : Fin n => (k.castAdd 4).succ.succ
  let w := fun k : Fin 4 => (k.natAdd n).succ.succ
  let φ : Fin 2 ⊕ Fin n → Fin (m+1) := Sum.elim ![0,j] v
  let T : MvPolynomial (Fin (m+1)) ℤ :=
    X j - (X (w 0)^2 + X (w 1)^2 + X (w 2)^2 + X (w 3)^2)
  let S := insert T (Q.toFinset.image (rename φ))
  have solve (x : Fin (m+1) → ℤ) : (∀ g ∈ S, eval x g = 0) ↔
      x j = x (w 0)^2 + x (w 1)^2 + x (w 2)^2 + x (w 3)^2 ∧
      ∀ g ∈ Q, eval (x ∘ φ) g = 0 := by
    simp [S,T,eval_rename,sub_eq_zero]
  refine ⟨m,j,S,?_,?_,?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hq
    · apply (totalDegree_sub _ _).trans
      refine max_le (by simp) ?_
      have sq (i : Fin (m+1)) : (X (R := ℤ) i ^ 2).totalDegree ≤ 2 :=
        (totalDegree_pow _ _).trans (by simp)
      exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((totalDegree_add _ _).trans (max_le (sq _) (sq _))) (sq _))) (sq _))
    · obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hq
      exact (totalDegree_rename_le _ _).trans (hd q (List.mem_toFinset.mp hq'))
  · intro x hx
    rw [((solve x).mp hx).1]
    positivity
  · intro e t
    let z : Fin 2 → ℕ := ![e,t]
    refine (h z).trans ?_
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares t
      let q : Fin 4 → ℤ := ![a,b,c,d]
      let x : Fin (m+1) → ℤ := Fin.cons (α := fun _ => ℤ) e
        (Fin.cons (α := fun _ => ℤ) t (Fin.append u q))
      have h0 : x 0 = e := by simp [x]
      have hj : x j = t := by simp [x,j]
      have hw (i : Fin 4) : x (w i) = q i := by simp [x,w]
      have hv (i : Fin n) : x (v i) = u i := by simp [x,v]
      have hφ : x ∘ φ = Sum.elim (fun i => (z i:ℤ)) u := by
        funext i
        rcases i with i|i
        · fin_cases i
          · exact h0
          · exact hj
        · exact hv i
      refine ⟨x,h0,hj,(solve x).mpr ⟨?_,by rw [hφ]; exact hu⟩⟩
      rw [hj,hw,hw,hw,hw]
      change (t : ℤ) = (a:ℤ)^2 + (b:ℤ)^2 + (c:ℤ)^2 + (d:ℤ)^2
      exact_mod_cast he.symm
    · rintro ⟨x,h0,hj,hx⟩
      have hφ : x ∘ φ = Sum.elim (fun i => (z i:ℤ)) (x ∘ v) := by
        funext i
        rcases i with i|i
        · fin_cases i
          · exact h0
          · exact hj
        · rfl
      exact ⟨x ∘ v,by rw [← hφ];exact ((solve x).mp hx).2⟩

end Quadratic

open Polynomial NumberField

section Readout

variable (P : Param) (k : ℕ) {K : Type} [Field K] [NumberField K]

/-- The residue and the coefficient of the square-zero parameter at branch zero. -/
def Jet (x : RatFunc K) (a : K) (p : K[X]) : Prop :=
  p.natDegree < M P k ∧ ∃ w : B P k K, io P k K w = x ∧
    ρ P k K false w = Tail P k K false a p

variable {P k} {x y : RatFunc K} {a b : K} {p q : K[X]}

lemma Jet.unique (h : Jet P k x a p) (g : Jet P k x b q) : a = b ∧ p = q := by
  obtain ⟨dp,r,rfl,hr⟩ := h
  obtain ⟨dq,s,hs,hq⟩ := g
  have he := ioin P k K hs
  subst s
  exact tail_unique P k K false dp dq (hr.symm.trans hq)

lemma Jet.add (h : Jet P k x a p) (g : Jet P k y b q) : Jet P k (x+y) (a+b) (p+q) := by
  obtain ⟨dp,r,rfl,hr⟩ := h
  obtain ⟨dq,s,rfl,hs⟩ := g
  refine ⟨lt_of_le_of_lt (natDegree_add_le _ _) (max_lt dp dq),r+s,map_add ..,?_⟩
  rw [map_add,hr,hs]
  simp only [Tail,map_add]
  ring

lemma Jet.mul (h : Jet P k x a p) (g : Jet P k y b q) :
    Jet P k (x*y) (a*b) (C a*q+C b*p) := by
  obtain ⟨dp,r,rfl,hr⟩ := h
  obtain ⟨dq,s,rfl,hs⟩ := g
  refine ⟨lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
    (lt_of_le_of_lt (natDegree_C_mul_le _ _) dq)
    (lt_of_le_of_lt (natDegree_C_mul_le _ _) dp)),r*s,map_mul ..,?_⟩
  rw [map_mul,hr,hs]
  simp only [Tail,map_add,map_mul,πC]
  linear_combination ε P k K false * π P k K false p * π P k K false q * cube P k K false

lemma Jet.const (ha : IsIntegral ℤ a) : Jet P k (algebraMap K (RatFunc K) a) a 0 := by
  let c : 𝓞 K := ⟨a,ha⟩
  refine ⟨by simpa using Mpos P k, κ P k K c,κio P k K c,?_⟩
  rw [ρκ,Tail,map_zero,mul_zero,add_zero]
  rfl

variable (P k) (K : Type) [Field K] [NumberField K] (U : Rule)

lemma hasJet (x : order P k K U) : ∃ a p, Jet P k x.val a p := by
  obtain ⟨w,hw,he⟩ := x.property
  obtain ⟨a,p,_,hd,ht⟩ := (show admissible P k K U w from hw)
  exact ⟨a,p false,hd false,w,he,ht false⟩

def θ (x : order P k K U) : K := (hasJet P k K U x).choose
def tail (x : order P k K U) : K[X] := (hasJet P k K U x).choose_spec.choose

lemma measured (x : order P k K U) :
    Jet P k x.val (θ P k K U x) (tail P k K U x) :=
  (hasJet P k K U x).choose_spec.choose_spec

lemma measured_zero : Jet P k (0 : RatFunc K) 0 0 := by
  simpa using (Jet.const (P:=P) (k:=k) (a:=(0:K)) isIntegral_zero)
lemma measured_one : Jet P k (1 : RatFunc K) 1 0 := by
  simpa using (Jet.const (P:=P) (k:=k) (a:=(1:K)) isIntegral_one)

def residue : order P k K U →+* K where
  toFun := θ P k K U
  map_zero' := ((measured P k K U 0).unique (measured_zero P k K)).1
  map_one' := ((measured P k K U 1).unique (measured_one P k K)).1
  map_add' x y := ((measured P k K U (x+y)).unique
    ((measured P k K U x).add (measured P k K U y))).1
  map_mul' x y := ((measured P k K U (x*y)).unique
    ((measured P k K U x).mul (measured P k K U y))).1

def diff (i : ℕ) (c : K) : order P k K U →+ K where
  toFun x := c*(tail P k K U x).coeff i
  map_zero' := by rw [((measured P k K U 0).unique (measured_zero P k K)).2,coeff_zero,mul_zero]
  map_add' x y := by rw [((measured P k K U (x+y)).unique
    ((measured P k K U x).add (measured P k K U y))).2,coeff_add,mul_add]

lemma product_rule (i : ℕ) (c : K) (x y : order P k K U) :
    diff P k K U i c (x*y) = residue P k K U x * diff P k K U i c y +
      residue P k K U y * diff P k K U i c x := by
  change c * (tail P k K U (x*y)).coeff i = θ P k K U x * (c*(tail P k K U y).coeff i) +
    θ P k K U y * (c*(tail P k K U x).coeff i)
  rw [((measured P k K U (x*y)).unique
    ((measured P k K U x).mul (measured P k K U y))).2,coeff_add,coeff_C_mul,coeff_C_mul]
  ring

end Readout

section Pencil

variable {R F : Type} [CommRing R] [Field F]

def Leibniz (φ : R →+* F) (δ : R →+ F) : Prop :=
  ∀ x y : R, δ (x*y) = φ x * δ y + φ y * δ x

lemma Leibniz.one {φ : R →+* F} {δ : R →+ F} (h : Leibniz φ δ) : δ 1 = 0 := by
  have e := h 1 1
  rw [map_one,one_mul,one_mul] at e
  exact add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by rw [← e,add_zero])

/-- Fibres of two derivations at a common character form integral subalgebras. -/
def fibre [Algebra ℤ R] (φ : R →+* F) (δ η : R →+ F) (hd : Leibniz φ δ) (he : Leibniz φ η)
    (s : F) : Subalgebra ℤ R :=
  { add_mem' := by
      intro x y hx hy
      change η x = s * δ x at hx
      change η y = s * δ y at hy
      change η (x+y) = s * δ (x+y)
      rw [map_add,map_add,hx,hy,mul_add]
    mul_mem' := by
      intro x y hx hy
      change η x = s * δ x at hx
      change η y = s * δ y at hy
      change η (x*y) = s * δ (x*y)
      rw [hd,he,hx,hy]
      ring
    carrier := {x | η x = s * δ x}
    zero_mem' := by simp
    one_mem' := by simp [hd.one,he.one]
    algebraMap_mem' z := by
      change η (algebraMap ℤ R z) = s * δ (algebraMap ℤ R z)
      have hz : algebraMap ℤ R z = (z:R) := map_intCast _ _
      rw [hz,← zsmul_one,map_zsmul,map_zsmul,hd.one,he.one,smul_zero,mul_zero] }

variable (P : Param) (k : ℕ) (K : Type) [Field K] [NumberField K] (U : Rule) (i : Fin k)

abbrev firstDiff := diff P k K U 0 1
abbrev secondDiff := diff P k K U (3 ^ i.val) ((-8:K)⁻¹)

def branch (s : K) : Subalgebra ℤ (RatFunc K) :=
  (fibre (residue P k K U) (firstDiff P k K U) (secondDiff P k K U i)
    (product_rule P k K U 0 1) (product_rule P k K U _ _) s).map (order P k K U).val

lemma branch_le (s : K) : branch P k K U i s ≤ order P k K U := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

lemma branch_iff (s : K) (x : order P k K U) :
    x.val ∈ branch P k K U i s ↔ secondDiff P k K U i x = s * firstDiff P k K U x := by
  constructor
  · rintro ⟨y,hy,h⟩
    have e : y = x := Subtype.ext h
    subst y
    exact hy
  · exact fun h => ⟨x,h,rfl⟩

lemma lower_jet {x} (hx : x ∈ order P k K ⊥) :
    x ∈ order P k K U ∧ ∃ a, Jet P k x a 0 := by
  obtain ⟨w,hw,rfl⟩ := hx
  obtain ⟨a,p,hp,hd,he⟩ := (show admissible P k K ⊥ w from hw)
  have hzero : p = 0 := by
    let b := Module.Free.chooseBasis ℚ K
    funext t
    ext n
    apply b.ext_elem
    intro j
    obtain ⟨v,hv,ev⟩ := hp (b.coord j)
    have hev := ev t n
    rw [(Submodule.mem_bot ..).mp hv,Pi.zero_apply,coeff_zero,Module.Basis.coord_apply] at hev
    rw [Pi.zero_apply,coeff_zero,map_zero,Finsupp.zero_apply]
    exact hev.symm
  subst p
  exact ⟨⟨w,⟨a,0,good_zero K U,hd,he⟩,rfl⟩,a,hd false,w,rfl,he false⟩

lemma lower_le (s : K) : order P k K ⊥ ≤ branch P k K U i s := by
  intro x hx
  obtain ⟨hx',a,ha⟩ := lower_jet P k K U hx
  let y : order P k K U := ⟨x,hx'⟩
  apply (branch_iff P k K U i s y).mpr
  have ht := ((measured P k K U y).unique ha).2
  change (-8 : K)⁻¹ * (tail P k K U y).coeff _ = s * (1*(tail P k K U y).coeff 0)
  simp [ht]

end Pencil

section Orders

variable (P : Param) (k : ℕ) (K : Type) [Field K] [NumberField K]

/-- The entire interval above the lower order consists of affine orders. -/
lemma intermediate_fg (R : Subalgebra ℤ (RatFunc K))
    (lo : order P k K ⊥ ≤ R) (hi : R ≤ ambient P k K) : R.FG := by
  let S := R.comap (embed P k K)
  have sub : A P k K ⊥ ≤ S := fun w hw => lo ⟨w,hw,rfl⟩
  have ofg : Algebra.FiniteType ℤ (𝓞 K) := by infer_instance
  have pfg : Algebra.FiniteType ℤ (𝓞 K)[X] := ofg.trans (by infer_instance)
  have _ : Algebra.FiniteType ℤ (B P k K) := pfg.trans (by infer_instance)
  have _ : Algebra.FiniteType S (B P k K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ S (B P k K)
  have integralS : Algebra.IsIntegral S (B P k K) := by
    constructor
    intro w
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion sub).toRingHom (RingHom.id _)
      (RingHom.ext fun _ => rfl) (SexticDescent.integral P k K ⊥ w)
  have fin : Module.Finite S (B P k K) := Algebra.IsIntegral.finite
  have fg : S.FG := S.fg_top.mp (fg_of_fg_of_fg ℤ S (B P k K)
    Algebra.FiniteType.out fin.fg_top Subtype.val_injective)
  have eq : S.map (embed P k K) = R := Subalgebra.map_comap_eq_self hi
  exact eq ▸ fg.map (embed P k K)

lemma intermediate_normal (R : Subalgebra ℤ (RatFunc K))
    (lo : order P k K ⊥ ≤ R) (hi : R ≤ ambient P k K) (z : RatFunc K) :
    IsIntegral R z ↔ z ∈ ambient P k K := by
  constructor
  · intro hz
    let f := embed P k K
    have hf : Function.Injective f := ioin P k K
    have _ : IsFractionRing f.range (RatFunc K) := fraction P k K ⊥ _ (lo.trans hi)
    have _ := SexticDescent.dom P k K
    have _ := SexticDescent.ic P k K
    have _ : IsIntegrallyClosed f.range :=
      IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective f hf).toRingEquiv
    have h : IsIntegral f.range z :=
      IsIntegral.map_of_comp_eq (Subalgebra.inclusion hi).toRingHom (RingHom.id _)
        (RingHom.ext fun _ => rfl) hz
    obtain ⟨w,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
    exact w.property
  · intro hz
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion lo).toRingHom (RingHom.id _)
      (RingHom.ext fun _ => rfl) ((normalized P k K ⊥ z).mpr hz)

def fixedFactor : ℤ[X] := W P k ^ 3

lemma factor_eq : aeval (RatFunc.X : RatFunc K) (fixedFactor P k) =
    io P k K (conductor P k K) := by
  rw [fixedFactor,SexticDescent.conductor,map_pow,map_pow,ioJ]

lemma factor_ne : aeval (RatFunc.X : RatFunc K) (fixedFactor P k) ≠ 0 := by
  rw [factor_eq]
  exact (map_ne_zero_iff _ (ioin P k K)).mpr (cond_ne P k K)

lemma props (R : Subalgebra ℤ (RatFunc K))
    (lo : order P k K ⊥ ≤ R) (hi : R ≤ ambient P k K) :
    R.FG ∧ (∀ a : K, algebraMap K (RatFunc K) a ∈ R ↔ IsIntegral ℤ a) ∧
    IsFractionRing R (RatFunc K) ∧ R ≤ full P k K ∧
    (∀ z, IsIntegral R z ↔ z ∈ full P k K) ∧
    ∀ z ∈ full P k K, aeval (RatFunc.X : RatFunc K) (fixedFactor P k) * z ∈ R := by
  rw [full_eq]
  refine ⟨intermediate_fg P k K R lo hi,?_,fraction P k K ⊥ R lo,hi,
    intermediate_normal P k K R lo hi,?_⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨x,hx⟩ := hi ha
      exact const_integral P k K x a hx
    · exact fun ha => lo ((small_constants P k K ⊥ a).mpr ha)
  · rintro _ ⟨x,rfl⟩
    exact lo ⟨_,cond_mul P k K ⊥ x,by
      change io P k K _ = _ * io P k K x
      rw [map_mul,factor_eq]⟩

end Orders

section Decoding

variable (P : Param) (k : ℕ) (K : Type) [Field K] [NumberField K]
  (U : Rule) (i : Fin k)

lemma amplitude (e : ℕ) : amp P ℚ false e ≠ 0 := by
  have hd : (0:ℚ) < P.d := by exact_mod_cast P.toCfg.d_pos
  simp only [amp,γ,Bool.false_eq_true,ite_false]
  positivity

/-- The first derivation has nonzero value on every solution. Division by
this value reads an actual exponent and is independent of constant field. -/
lemma readings (e : ℕ) (n : Fin k → ℤ) (x y : order P k K U)
    (hx : Jet P k x.val (offset P K P.a) (recordX P k K false e n))
    (hy : Jet P k y.val (offset P K P.b) 0) :
    firstDiff P k K U x ≠ 0 ∧
    secondDiff P k K U i x = n i * firstDiff P k K U x ∧
    firstDiff P k K U y = 0 ∧ secondDiff P k K U i y = 0 := by
  have tx := ((measured P k K U x).unique hx).2
  have ty := ((measured P k K U y).unique hy).2
  have hne : algebraMap ℚ K (amp P ℚ false e) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (amplitude P e)
  have f (z : order P k K U) : firstDiff P k K U z = (tail P k K U z).coeff 0 :=
    one_mul _
  have g (z : order P k K U) : secondDiff P k K U i z =
      (-8:K)⁻¹ * (tail P k K U z).coeff (3 ^ i.val) := rfl
  rw [← record_cast] at tx
  simp only [f,g,tx,ty,coeff_map,constant_term,input_term,reweight,Bool.false_eq_true,ite_false,
    map_intCast,map_mul,map_neg,map_ofNat,coeff_zero,mul_zero,ne_eq]
  exact ⟨hne,by field_simp,trivial,trivial⟩

lemma decoder (hK : ¬P.p ∣ Module.finrank ℚ K) (hs : sizeOK P K)
    (e : ℕ) (x y : order P k K U) (h : curve P e x.val y.val) :
    rational K x.val ∧ rational K y.val ∧ firstDiff P k K U x ≠ 0 ∧
    firstDiff P k K U y = 0 ∧ secondDiff P k K U i y = 0 ∧
    ∃ n : Fin k → ℤ, (fun t => recordX P k ℚ t e n) ∈ U ∧
      secondDiff P k K U i x = n i * firstDiff P k K U x := by
  obtain ⟨a,ha,ea⟩ := x.property
  obtain ⟨b,hb,eb⟩ := y.property
  change io P k K a = x.val at ea
  change io P k K b = y.val at eb
  have h' := (down P (io P k K) (ioin P k K) e a b).mp (by rwa [ea,eb])
  obtain ⟨c,p,_,_,eth⟩ := (show admissible P k K U b from hb)
  obtain ⟨n,hn⟩ := SexticDescent.select P k K hK hs e a b c
    (fun t => by rw [eth];exact Tail.head ..) h'
  have hrat := rational_pair P k K e a b n hn
  rw [ea,eb] at hrat
  obtain ⟨hx,hi,hy,hy'⟩ := readings P k K U i e n x y
    ⟨record_deg P k K false e n,a,ea,(coordinates P k K false e n a b hn).1⟩
    ⟨by simpa using Mpos P k,b,eb,(coordinates P k K false e n a b hn).2⟩
  exact ⟨hrat.1,hrat.2,hx,hy,hy',n,(recognize P k K U e n a b hn).mp ⟨ha,hb⟩,hi⟩

lemma encoder (e : ℕ) (n : Fin k → ℤ) (hn : (fun t => recordX P k ℚ t e n) ∈ U) :
    ∃ x ∈ branch P k K U i (n i), ∃ y ∈ branch P k K U i (n i), curve P e x y := by
  obtain ⟨a,b,h⟩ := exists_point P k K e n
  obtain ⟨ha,hb⟩ := (recognize P k K U e n a b h).mpr hn
  let x : order P k K U := ⟨_, (order_mem P k K U a).mpr ha⟩
  let y : order P k K U := ⟨_, (order_mem P k K U b).mpr hb⟩
  obtain ⟨_,hi,hy,hy'⟩ := readings P k K U i e n x y
    ⟨record_deg P k K false e n,a,rfl,(coordinates P k K false e n a b h).1⟩
    ⟨by simpa using Mpos P k,b,rfl,(coordinates P k K false e n a b h).2⟩
  exact ⟨x.val,(branch_iff P k K U i _ x).mpr hi,y.val,
    (branch_iff P k K U i _ y).mpr (by rw [hy,hy',mul_zero]),lift_curve P k K e a b n h⟩

end Decoding

section Spectrum

variable (P : Param) (m : ℕ) (j : Fin (m+1)) (S : Finset (MvPolynomial (Fin (m+1)) ℤ))

abbrev mark := varWire (m+1) 2 j

lemma wired (hS : ∀ g ∈ S, g.totalDegree ≤ 2) (e : ℕ) (n : Fin (arity m) → ℤ) :
    (fun t => recordX P (arity m) ℚ t e n) ∈ gate P m S ↔
    ∃ x : Fin (m+1) → ℤ, x 0 = (e:ℤ) ∧ (∀ g ∈ S, MvPolynomial.eval x g = 0) ∧
      n = liftSol (m+1) 2 x := by
  have h₀ : 4*amp P ℚ false e ≠ 0 := mul_ne_zero (by norm_num) (amplitude P e)
  change linH _ _ S (recordX P (arity m) ℚ false e n) ∧
    reads P _ _ (fun t => recordX P (arity m) ℚ t e n) ↔ _
  rw [reads_iff,record_closed,lin_scale _ _ _ _ (-1/17) h₀ (by norm_num),
    show reweight (arity m) false n = n from rfl,linH_iff _ 2 S hS]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    rw [liftSol_varWire] at he
    exact ⟨x,he,hx,rfl⟩
  · rintro ⟨x,he,hx,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(liftSol_varWire (m+1) 2 x 0).trans he⟩

lemma read_label (hs : Labeled m j S) (e : ℕ) (n : Fin (arity m) → ℤ)
    (h : (fun t => recordX P (arity m) ℚ t e n) ∈ gate P m S) :
    ∃ a : ℕ, n (mark m j) = a ∧ traceSet e a := by
  obtain ⟨x,h0,hx,rfl⟩ := (wired P m S hs.1 e n).mp h
  have he := Int.toNat_of_nonneg (hs.2.1 x hx)
  exact ⟨(x j).toNat,(liftSol_varWire _ _ _ _).trans he.symm,
    (hs.2.2 _ _).mpr ⟨x,h0,he.symm,hx⟩⟩

variable (K : Type) [Field K] [NumberField K]

abbrev topOrder := order P (arity m) K (gate P m S)
abbrev slopeOrder := branch P (arity m) K (gate P m S) (mark m j)
abbrev leftD := firstDiff P (arity m) K (gate P m S)
abbrev rightD := secondDiff P (arity m) K (gate P m S) (mark m j)

lemma partition (hl : Labeled m j S)
    (hK : ¬P.p ∣ Module.finrank ℚ K) (hs : sizeOK P K)
    (e : ℕ) (x y : topOrder P m S K) (h : curve P e x.val y.val) :
    rational K x.val ∧ rational K y.val ∧ leftD P m S K x ≠ 0 ∧
    leftD P m S K y = 0 ∧ rightD P m j S K y = 0 ∧
    ∃ a : ℕ, rightD P m j S K x = (a:K) * leftD P m S K x ∧ traceSet e a := by
  obtain ⟨rx,ry,hx,hy,hy',n,hn,he⟩ := decoder P _ K _ (mark m j) hK hs e x y h
  obtain ⟨a,ha,ht⟩ := read_label P m j S hl e n hn
  rw [ha,Int.cast_natCast] at he
  exact ⟨rx,ry,hx,hy,hy',a,he,ht⟩

theorem spectrum (hl : Labeled m j S)
    (hK : ¬P.p ∣ Module.finrank ℚ K) (hs : sizeOK P K) (e : ℕ) (s : K) :
    (∃ x ∈ slopeOrder P m j S K s, ∃ y ∈ slopeOrder P m j S K s, curve P e x y) ↔
      ∃ a : ℕ, s = (a:K) ∧ traceSet e a := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    let u : topOrder P m S K := ⟨x,branch_le P _ K _ _ _ hx⟩
    let v : topOrder P m S K := ⟨y,branch_le P _ K _ _ _ hy⟩
    obtain ⟨_,_,hu,_,_,a,ha,ht⟩ := partition P m j S K hl hK hs e u v h
    have eq := (branch_iff P _ K _ (mark m j) s u).mp hx
    exact ⟨a,mul_right_cancel₀ hu (eq.symm.trans ha),ht⟩
  · rintro ⟨a,rfl,ht⟩
    obtain ⟨x,h0,hx,hx'⟩ := (hl.2.2 e a).mp ht
    have hn := (wired P m S hl.1 e (liftSol (m+1) 2 x)).mpr ⟨x,h0,hx',rfl⟩
    have h := encoder P _ K _ (mark m j) e _ hn
    rw [mark,liftSol_varWire,hx,Int.cast_natCast] at h
    exact h

end Spectrum

section Directions

variable {K : Type} [Field K] [NumberField K]

lemma integer_scale (t : K) : ∃ a b : 𝓞 K, (b:K) ≠ 0 ∧ (a:K) = t*b := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (𝓞 K) t
  have hn : (b:K) ≠ 0 := fun he => nonZeroDivisors.ne_zero hb (Subtype.ext he)
  exact ⟨a,b,hn,(div_eq_iff hn).mp h⟩

/-- Two independent readings suffice for all field-valued slopes, without
enlarging the coefficient ring to a field. -/
lemma all_slopes {R : Type} [CommRing R] {φ : R →+* K} {δ η : R →+ K}
    (dδ : Leibniz φ δ) (dη : Leibniz φ η)
    (hc : ∀ c : 𝓞 K, ∃ z : R, φ z = (c:K) ∧ δ z = 0 ∧ η z = 0)
    (u v : R) (hu : δ u ≠ 0) (hv : δ v ≠ 0) (eu : η u = 0) (ev : η v = δ v)
    (s : K) : ∃ x : R, δ x ≠ 0 ∧ η x = s*δ x := by
  obtain ⟨a,b,hb,h⟩ := integer_scale ((1-s)/δ u)
  obtain ⟨c,d,hd,h'⟩ := integer_scale (s/δ v)
  obtain ⟨z,hz,dz,ez⟩ := hc (a*d)
  obtain ⟨w,hw,dw,ew⟩ := hc (c*b)
  have ha : (a:K)*δ u = (1-s)*b := by rw [h];field_simp
  have hc' : (c:K)*δ v = s*d := by rw [h'];field_simp
  have mulCast (x y : 𝓞 K) : ((x*y : 𝓞 K) : K) = (x:K)*(y:K) := rfl
  have eq : δ (z*u+w*v) = (b:K)*d := by
    rw [map_add,dδ,dδ,hz,hw,dz,dw]
    simp only [mul_zero,add_zero,mulCast]
    linear_combination (d:K)*ha + (b:K)*hc'
  refine ⟨z*u+w*v,eq.symm ▸ mul_ne_zero hb hd,?_⟩
  rw [eq,map_add,dη,dη,ew,ez,eu,ev,hw]
  simp only [mul_zero,add_zero,zero_add,mulCast]
  linear_combination (b:K)*hc'

end Directions

section Assembly

variable (P : Param) (m : ℕ) (j : Fin (m+1)) (S : Finset (MvPolynomial (Fin (m+1)) ℤ))
  (K : Type) [Field K] [NumberField K]

abbrev origin := residue P (arity m) K (gate P m S)

lemma on_constants (x : topOrder P m S K) (c : K) (hx : x.val = algebraMap K (RatFunc K) c) :
    origin P m S K x = c ∧ leftD P m S K x = 0 ∧ rightD P m j S K x = 0 := by
  have hc := (small_constants P (arity m) K (gate P m S) c).mp (hx ▸ x.property)
  have h : Jet P (arity m) x.val c 0 := by rw [hx]; exact Jet.const hc
  obtain ⟨ha,ht⟩ := (measured P _ K _ x).unique h
  refine ⟨ha,?_,?_⟩
  · change (1:K)*(tail P _ K _ x).coeff 0 = 0
    rw [ht,coeff_zero,mul_zero]
  · change (-8:K)⁻¹*(tail P _ K _ x).coeff _ = 0
    rw [ht,coeff_zero,mul_zero]

lemma all_directions (hl : Labeled m j S)
    (hK : ¬P.p ∣ Module.finrank ℚ K) (hs : sizeOK P K) :
    ∀ s : K, ∃ x : topOrder P m S K, leftD P m S K x ≠ 0 ∧
      rightD P m j S K x = s*leftD P m S K x := by
  have along (a : ℕ) :
      ∃ x : topOrder P m S K, leftD P m S K x ≠ 0 ∧
        rightD P m j S K x = (a:K)*leftD P m S K x := by
    obtain ⟨x,hx,y,hy,h⟩ := (spectrum P m j S K hl hK hs 0 a).mpr ⟨a,rfl,calibration a⟩
    let u : topOrder P m S K := ⟨x,branch_le P _ K _ _ _ hx⟩
    let v : topOrder P m S K := ⟨y,branch_le P _ K _ _ _ hy⟩
    exact ⟨u,(partition P m j S K hl hK hs 0 u v h).2.2.1,(branch_iff P _ K _ _ _ u).mp hx⟩
  obtain ⟨u,hu,eu⟩ := along 0
  obtain ⟨v,hv,ev⟩ := along 1
  rw [Nat.cast_zero,zero_mul] at eu
  rw [Nat.cast_one,one_mul] at ev
  refine all_slopes (φ := origin P m S K) (product_rule P _ K _ _ _) (product_rule P _ K _ _ _)
    ?_ u v hu hv eu ev
  intro c
  let x : topOrder P m S K := ⟨algebraMap K (RatFunc K) c,(small_constants P _ K _ c).mpr c.property⟩
  exact ⟨x,on_constants P m j S K x c rfl⟩

end Assembly

end SlopeSpectrum
end

open SlopeSpectrum SexticDescent


theorem Conjectures.CenterManuscripts.SexticDirections : (by
  classical
  exact ∃ H : ℕ → ℕ → Prop,
    REPred (fun v : Fin 2 → ℕ => H (v 0) (v 1)) ∧ (∀ n, H 0 n) ∧
    (∀ W : ℕ → Prop, REPred W → ∃ i : ℕ, ∀ n e : ℕ,
      (W (Nat.pair n e) ↔ H (e+1) (Nat.pair i n))) ∧
    ∀ N : ℕ, Nat.Prime N → 5 ≤ N → N ≠ 11 → N ≠ 53 →
    let d : ℤ := 17*(2^N-1)
    ∀ a b : ℤ, d ∣ 7*a-45000 → d ∣ 7*b-27000 →
    ∀ p : ℕ, Nat.Prime p → ∃ F Q : Polynomial ℤ, F ≠ 0 ∧
    ∀ (K : Type) [Field K] [NumberField K], let h := Module.finrank ℚ K
    ¬ p ∣ h → (Odd h ∨ 7^h < 2^(N-1)) →
    let T := (RatFunc.X : RatFunc K)
    let inc := algebraMap K (RatFunc K)
    let c := Polynomial.aeval T Q
    let B := Algebra.adjoin ℤ (insert T (insert (Polynomial.aeval T F)⁻¹
      {z | ∃ k : K, IsIntegral ℤ k ∧ inc k = z}))
    let finiteOrder := fun R : Subalgebra ℤ (RatFunc K) =>
      R.FG ∧ (∀ k : K, inc k ∈ R ↔ IsIntegral ℤ k) ∧ IsFractionRing R (RatFunc K) ∧
      R ≤ B ∧ (∀ z : RatFunc K, IsIntegral R z ↔ z ∈ B) ∧ (∀ z ∈ B, c*z ∈ R)
    let sol := fun (e : ℕ) (x y : RatFunc K) =>
      let U : Polynomial (RatFunc K) := Polynomial.X
      let V := (U-1)*(U-2)
      Polynomial.resultant (V^2*(U^2+Polynomial.C ((d:RatFunc K)*e)*U+1)-Polynomial.C (a+d*x)*U)
        (V^3-Polynomial.C (b+d*y)*U) = 0
    let rat := fun x : RatFunc K =>
      ∃ f g : Polynomial ℤ, g ≠ 0 ∧ x = Polynomial.aeval T f / Polynomial.aeval T g
    c ≠ 0 ∧ ∃ (A : Subalgebra ℤ (RatFunc K)) (φ : A →+* K) (δ η : A →+ K)
      (D : K → Subalgebra ℤ (RatFunc K)),
      finiteOrder A ∧
      (∀ x : A, ∀ b : K, x.val = inc b → φ x = b ∧ δ x = 0 ∧ η x = 0) ∧
      (∀ x y : A, δ (x*y) = φ x*δ y + φ y*δ x ∧ η (x*y) = φ x*η y + φ y*η x) ∧
      (∀ s : K, finiteOrder (D s) ∧ D s ≤ A ∧
        (∀ z : A, z.val ∈ D s ↔ η z = s*δ z) ∧ (∃ z : A, δ z ≠ 0 ∧ η z = s*δ z)) ∧
      (∀ e : ℕ, ∀ x y : A, sol e x.val y.val →
        rat x.val ∧ rat y.val ∧ δ x ≠ 0 ∧ δ y = 0 ∧ η y = 0 ∧
        ∃ n : ℕ, η x = (n:K)*δ x ∧ H e n) ∧
      ∀ (e : ℕ) (s : K), ((∃ x ∈ D s, ∃ y ∈ D s, sol e x y) ↔
        ∃ n : ℕ, s = (n:K) ∧ H e n)) := by
  refine ⟨traceSet,trace_re,calibration,universal,?_⟩
  intro N hN h5 h11 h53 d a b ha hb p hp
  let P : SexticDescent.Param := ⟨⟨N,hN,h5,h11,h53,a,b,ha,hb⟩,p,hp⟩
  obtain ⟨m,j,S,hl⟩ := labeled
  let k := arity m
  let G := gate P m S
  let i := mark m j
  refine ⟨D P k,fixedFactor P k,(primitive P k).ne_zero,?_⟩
  intro K _ _ h hK hs T inc c B finiteOrder sol rat
  have hi := small_le P k K G
  have lo := (lower_le P k K G i 0).trans (branch_le P k K G i 0)
  refine ⟨factor_ne P k K,topOrder P m S K,origin P m S K,leftD P m S K,rightD P m j S K,
    slopeOrder P m j S K,props P k K _ lo hi,on_constants P m j S K,?_,?_,
    partition P m j S K hl hK hs,spectrum P m j S K hl hK hs⟩
  · intro x y
    exact ⟨product_rule P k K G _ _ x y,product_rule P k K G _ _ x y⟩
  · intro s
    have hle := branch_le P k K G i s
    exact ⟨props P k K _ (lower_le P k K G i s) (hle.trans hi),hle,
      branch_iff P k K G i s,all_directions P m j S K hl hK hs s⟩
