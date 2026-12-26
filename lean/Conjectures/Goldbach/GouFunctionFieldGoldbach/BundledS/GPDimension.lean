import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTensor
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTransitions
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPCharges
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPGarden
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPChain
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPSaturation
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPSlots
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPComparison
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPDictionary

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPFaces
section
-- Adapted from DswStepPerturbedSawinSum/Faces by @xiao-qiu-qiu 10423e4295.


/- SilentCube -/
section
noncomputable section
namespace GpFruit.Silent.Tate

open GammaDwork Finset
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {I E J : Type}

def put (i : I) : Coeffs p E J →L[ℂ_[p]] Coeffs p (I × E) J :=
  labels (fun e => some (i,e))

def get (i : I) : Coeffs p (I × E) J →L[ℂ_[p]] Coeffs p E J :=
  labels (fun z => if z.1 = i then some z.2 else none)

theorem put_basis (i : I) (e : E) (m : J →₀ ℕ) :
    put i (basis p e m) = basis p (i,e) m := by
  rw [put,labels_basis]
  rfl

theorem get_put (i : I) (x : Coeffs p E J) : get i (put i x) = x :=
  Inclusion.cancels
    ⟨Prod.mk i,fun z => if z.1 = i then some z.2 else none,fun _ => by simp⟩ x

theorem get_put_ne {i k : I} (h : i ≠ k) (x : Coeffs p E J) : get i (put k x) = 0 := by
  have he : (get i).comp (put k) = (0 : Operator p E J) := by
    apply ext_basis
    intro e m
    simp [put_basis,get,labels_basis,h.symm]
  exact DFunLike.congr_fun he x

theorem ext_put {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
    {X Y : Coeffs p (I × E) J →L[ℂ_[p]] V}
    (h : ∀ (i : I) (x : Coeffs p E J), X (put i x) = Y (put i x)) : X = Y := by
  apply ext_basis
  rintro ⟨i,e⟩ m
  rw [← put_basis,h]

variable [Fintype I]

def scatter (f : I → I) (T : I → Operator p E J) : Operator p (I × E) J :=
  ∑ i, (put (f i)).comp ((T i).comp (get i))

theorem scatter_put (f : I → I) (T : I → Operator p E J) (i : I) (x : Coeffs p E J) :
    scatter f T (put i x) = put (f i) (T i x) := by
  rw [scatter,sum_apply,sum_eq_single i]
  · simp only [ContinuousLinearMap.comp_apply,get_put]
  · intro k _ hk
    simp only [ContinuousLinearMap.comp_apply,get_put_ne hk,map_zero]
  · simp

theorem scatter_comp (f g : I → I) (T U : I → Operator p E J) :
    (scatter g U).comp (scatter f T) =
      scatter (g ∘ f) (fun i => (U (f i)).comp (T i)) := by
  apply ext_put
  intro i x
  simp only [ContinuousLinearMap.comp_apply,scatter_put,Function.comp_apply]

theorem scatter_nuclear (f : I → I) {T : I → Operator p E J} (ht : ∀ i, IsNuclear (T i)) :
    IsNuclear (scatter f T) :=
  Nuclear.sum_nuclear _ _ fun i => ((ht i).comp_right (get i)).comp_left (put (f i))

theorem trace_scatter (f : I → I) {T : I → Operator p E J} (ht : ∀ i, IsNuclear (T i)) :
    nuclearTrace (scatter f T) = ∑ i, if f i = i then nuclearTrace (T i) else 0 := by
  rw [scatter,Nuclear.trace_sum _ _ (fun i => ((ht i).comp_right (get i)).comp_left (put (f i)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← nuclearTrace_comp_comm ((ht i).comp_right (get i)) (put (f i))]
  split
  next h =>
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,h,get_put]
  next h =>
    have he : ((T i).comp (get i)).comp (put (f i)) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp [get_put_ne (Ne.symm h)]
    rw [he,nuclearTrace_zero]

def grading (w : I → ℂ_[p]) : Operator p (I × E) J :=
  scatter id (fun i => w i • (1 : Operator p E J))

theorem grading_put (w : I → ℂ_[p]) (i : I) (x : Coeffs p E J) :
    grading w (put i x) = w i • put i x := by
  rw [grading,scatter_put]
  change put i (w i • x) = _
  rw [map_smul]

theorem trace_graded (w : I → ℂ_[p]) (f : I → I) {T : I → Operator p E J}
    (ht : ∀ i, IsNuclear (T i)) :
    nuclearTrace ((scatter f T).comp (grading w)) =
      ∑ i, if f i = i then w i * nuclearTrace (T i) else 0 := by
  have he : (scatter f T).comp (grading w) = scatter f (fun i => w i • T i) := by
    apply ext_put
    intro i x
    rw [ContinuousLinearMap.comp_apply,grading_put,map_smul,scatter_put,scatter_put]
    change _ = put (f i) (w i • T i x)
    rw [map_smul]
  rw [he,trace_scatter _ (fun i => (ht i).smul (w i))]
  simp only [nuclearTrace_smul]

section Exterior
variable {A : Type} [Fintype A] [LinearOrder A] (σ : Equiv.Perm A)

/- The direct sum of all faces, with the actual Koszul orientation on every block. -/
abbrev Faces (p : ℕ) [Fact p.Prime] (A E J : Type) := Coeffs p (Finset A × E) J

def signed (T : Finset A → Operator p E J) : Operator p (Finset A × E) J :=
  scatter (Digits.send σ) (fun s => twist ℂ_[p] σ s • T s)

def degreeSign : Operator p (Finset A × E) J :=
  grading (fun s : Finset A => (-1 : ℂ_[p]) ^ s.card)

omit [LinearOrder A] in
theorem degreeSign_put (s : Finset A) (x : Coeffs p E J) :
    degreeSign (put s x) = (-1 : ℂ_[p]) ^ s.card • put s x :=
  grading_put _ _ _

theorem signed_put (T : Finset A → Operator p E J) (s : Finset A) (x : Coeffs p E J) :
    signed σ T (put s x) = twist ℂ_[p] σ s • put (Digits.send σ s) (T s x) := by
  rw [signed,scatter_put]
  change put (Digits.send σ s) (twist ℂ_[p] σ s • T s x) = _
  rw [map_smul]

theorem signed_comp (ρ : Equiv.Perm A) (T U : Finset A → Operator p E J) :
    (signed ρ U).comp (signed σ T) =
      signed (ρ * σ) (fun s => (U (Digits.send σ s)).comp (T s)) := by
  apply ext_put
  intro s x
  rw [ContinuousLinearMap.comp_apply,signed_put,map_smul,signed_put,signed_put,
    ContinuousLinearMap.comp_apply,smul_smul,Digits.twist_mul,Digits.send_mul]

theorem signed_one (T : Finset A → Operator p E J) (s : Finset A) (x : Coeffs p E J) :
    signed 1 T (put s x) = put s (T s x) := by
  rw [signed_put,Digits.send_one,Digits.twist_one,one_smul]

theorem signed_nuclear {T : Finset A → Operator p E J} (ht : ∀ s, IsNuclear (T s)) :
    IsNuclear (signed σ T) :=
  scatter_nuclear _ (fun s => (ht s).smul _)

theorem signed_grade (T : Finset A → Operator p E J) :
    (signed σ T).comp degreeSign = degreeSign.comp (signed σ T) := by
  apply ext_put
  intro s x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,degreeSign_put,
    map_smul,signed_put,map_smul,degreeSign_put,Digits.send_card,
    smul_comm]

set_option maxHeartbeats 700000 in
theorem trace_signed {T : Finset A → Operator p E J} (ht : ∀ s, IsNuclear (T s)) :
    nuclearTrace ((signed σ T).comp degreeSign) =
      ∑ s : Stable σ, (-1 : ℂ_[p]) ^ s.val.card * koszul σ s ℂ_[p] *
        nuclearTrace (T s.val) := by
  rw [signed,degreeSign,trace_graded _ _ (fun s => (ht s).smul _)]
  let P (s : Finset A) := ∀ i, σ i ∈ s ↔ i ∈ s
  let f (s : Finset A) := (-1 : ℂ_[p]) ^ s.card * twist ℂ_[p] σ s * nuclearTrace (T s)
  have he : (∑ s ∈ univ.filter P, f s) = ∑ s : Stable σ, f s.val :=
    sum_subtype _ (p := P) (by simp) f
  simp_rw [koszul_twist]
  refine Eq.trans ?_ he
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : P s
  · rw [ite_eq_left hs,ite_eq_left ((Digits.send_fixed σ s).mpr hs),nuclearTrace_smul]
    exact (mul_assoc _ _ _).symm
  rw [ite_eq_right hs,ite_eq_right (mt (Digits.send_fixed σ s).mp hs)]

variable [Fintype E] [Fintype J] (τ : Equiv.Perm J) {q : ℂ_[p]} {a : J → ℂ_[p]}

def assembled (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U V : Operator p E J) :
    Operator p (Finset A × (A → E)) J :=
  signed σ (fun s => common σ τ hq ha (onRows U V s))

theorem assembled_nuclear (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U V : Operator p E J) :
    IsNuclear (assembled σ τ hq.le ha U V) := by
  apply signed_nuclear
  intro s
  exact (branch_trace τ (fun e => diagonal (productColumns (B := fun _ => E) σ
    (fun i x => onRows U V s i (basis p x 0)) e)) hq ha).1

variable [DecidableEq J]

theorem trace_assembled (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U V : Operator p E J) :
    nuclearTrace ((assembled σ τ hq.le ha U V).comp degreeSign) =
      superTrace σ τ hq.le ha U V := by
  exact trace_signed σ (T := fun s => common σ τ hq.le ha (onRows U V s))
    (fun s => (branch_trace τ (fun e => diagonal (productColumns (B := fun _ => E) σ
      (fun i x => onRows U V s i (basis p x 0)) e)) hq ha).1)

theorem assembled_ratio {b : ℕ} [NeZero b] {U : Operator p E J} {D : Operator p Unit J}
    (c : E) (hU : Semilinear U τ ((p^b : ℕ) : ℂ_[p]) a)
    (hD : Semilinear D τ ((p^b : ℕ) : ℂ_[p]) a)
    (nu : ‖U‖ ≤ 1) (nd : ‖D‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    GpFruit.Grid.ratio σ τ p b * (∏ z : Cycles σ,
      (nuclearTrace (U ^ Fintype.card (Rows σ z)) -
        nuclearTrace (D ^ Fintype.card (Rows σ z)))) =
      nuclearTrace ((assembled σ τ (power_contract p b).le ha U ((relation c).pad D)).comp
        degreeSign) := by
  rw [trace_assembled σ τ (power_contract p b) ha,zero_ratio σ τ c hU hD nu nd ha]

end Exterior
end GpFruit.Silent.Tate
end
end

/- RankDepth -/
section
open MvPolynomial GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Depth

variable {J K S V Y : Type} [CommRing S] [AddCommGroup V] [Module S V]
    [AddCommGroup Y] [Module S Y] {L : ℕ}

/- C i projects the entire ordered complex onto marked chains at i.
The augmentation W is allowed to take values in a larger free module.
Its range need not have a chosen equivariant section. -/
structure Augmented (S V Y : Type) [CommRing S] [AddCommGroup V] [Module S V]
    [AddCommGroup Y] [Module S Y] (L : ℕ) where
  d : Module.End S V
  W : V →ₗ[S] Y
  C : ℕ → Module.End S V
  idem : ∀ i x, C i (C i x) = C i x
  square : ∀ x, d (d x) = 0
  zero : ∀ x, W (d x) = 0
  ground : ∀ x, d (C 0 x) = 0
  above : ∀ i x, W (C (i+1) x) = 0
  chain : ∀ i x, d (C (i+1) x) = C i (d x)
  stop : ∀ i, L < i → ∀ x, C i x = 0

namespace Augmented

variable (T : Augmented S V Y L)

def proj : ℕ → Module.End S (V × Y)
  | 0 => (0 : (V × Y) →ₗ[S] V).prod (LinearMap.snd S V Y)
  | i+1 => ((T.C i).comp (LinearMap.fst S V Y)).prod 0

def total : Module.End S (V × Y) := (T.d.prod T.W).comp (LinearMap.fst S V Y)

lemma proj_start (x : V × Y) : T.proj 0 x = (0,x.2) := rfl

lemma proj_succ (i : ℕ) (x : V × Y) : T.proj (i+1) x = (T.C i x.1,0) := rfl

lemma total_at (x : V × Y) : T.total x = (T.d x.1,T.W x.1) := rfl

def pieces : Pieces S (V × Y) (L+1) where
  piece i := LinearMap.range (T.proj i)
  proj := T.proj
  into i x := ⟨x,rfl⟩
  fix i x hx := by
    obtain ⟨z,rfl⟩ := hx
    cases i with
    | zero => rfl
    | succ i => simp only [proj_succ,T.idem]
  D := T.total
  square x := by rw [total_at,total_at,T.square,T.zero]; rfl
  down i x hx := by
    obtain ⟨z,rfl⟩ := hx
    refine ⟨T.total (T.proj (i+1) z),?_⟩
    cases i with
    | zero => simp only [proj_start,proj_succ,total_at,T.ground]
    | succ i => simp only [proj_succ,total_at,T.above,T.chain,T.idem]
  length i hi x hx := by
    obtain ⟨z,rfl⟩ := hx
    cases i with
    | zero => omega
    | succ i => rw [proj_succ,T.stop i (by omega)]; rfl

/-- No degree condition or marking is needed on the primitive. -/
def Killed (a : S) : Prop :=
  ∀ i x, T.C i x = x → T.d x = 0 → T.W x = 0 → ∃ y, T.d y = a • x

lemma kill_total {a : S} (hk : T.Killed a) (i : ℕ) (x : V × Y)
    (hx : x ∈ T.pieces.piece (i+1)) (hz : T.pieces.D x = 0) :
    ∃ y ∈ T.pieces.piece (i+2), a • x = T.pieces.D y := by
  obtain ⟨z,rfl⟩ := hx
  change (T.d (T.C i z.1),T.W (T.C i z.1)) = ((0 : V),(0 : Y)) at hz
  obtain ⟨y,hy⟩ := hk i _ (T.idem i z.1) (Prod.mk.inj hz).1 (Prod.mk.inj hz).2
  refine ⟨T.proj (i+2) (y,0),⟨_,rfl⟩,?_⟩
  change a • T.proj (i+1) z = T.total (T.proj (i+2) (y,0))
  simp only [proj_succ,total_at,T.chain,T.above,hy,map_smul,T.idem,Prod.smul_mk,smul_zero]

section
variable [Field K] [Fintype J] [Module (MvPolynomial J K) V] [Module (MvPolynomial J K) Y]

theorem resolved (T : Augmented (MvPolynomial J K) V Y L)
    [Module.Free (MvPolynomial J K) (V × Y)] [Module.Finite (MvPolynomial J K) (V × Y)]
    (hl : L+1 ≤ Fintype.card J) (r : ℕ) (hk : ∀ j : J, T.Killed (X j ^ r))
    (i : ℕ) (x : V) (hx : T.C i x = x) (hd : T.d x = 0) (hw : T.W x = 0) :
    ∃ y : V, T.C (i+1) y = y ∧ T.d y = x := by
  let f := (Fintype.equivFin J).symm
  let w (n : ℕ) := if hn : n < Fintype.card J then f ⟨n,hn⟩ else f ⟨0,by omega⟩
  have hne (j : ℕ) (hj : j < L+1) (i : ℕ) (hi : i < j) : w i ≠ w j := by
    intro he
    have hj' : j < Fintype.card J := lt_of_lt_of_le hj hl
    have hi' := hi.trans hj'
    simp only [w,dif_pos hi',dif_pos hj'] at he
    exact hi.ne (congrArg Fin.val (f.injective he))
  let P := fun _ : ℕ => (Polynomial.X : Polynomial K)^r
  let b := Module.Free.chooseBasis (MvPolynomial J K) (V × Y)
  let U := T.pieces.reduce b (parameter w P)
    (fun j hj => monic_regular (w := w) (p := P) (hne j hj) (Polynomial.monic_X_pow r))
  have ha : U.Annihilates := by
    intro t _ n u hu hd
    change ∃ z ∈ T.pieces.piece (n+2), parameter w P t • u = T.pieces.D z
    rw [parameter,show P t = Polynomial.X ^ r from rfl,map_pow,Polynomial.aeval_X]
    exact T.kill_total (hk _) n u hu hd
  have hmem : (x,0) ∈ U.piece (i+1) :=
    ⟨(x,0),by change T.proj (i+1) (x,0) = _; rw [proj_succ,hx]⟩
  have hz : U.D (x,0) = 0 := by
    change T.total (x,0) = 0
    rw [total_at,hd,hw]
    rfl
  obtain ⟨y,hy,he⟩ := U.positive_exact ha i (x,0) hmem hz
  refine ⟨y.1,?_,congrArg Prod.fst he⟩
  exact congrArg Prod.fst (T.pieces.fix (i+2) y hy)

end
end Augmented
end GpFruit.Rank.Depth
end
end

/- RankOrderedExact -/
section
section
open Finset GpFruit.Fiber.Koszul GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Ordered

variable {A J R : Type} [CommRing R]

abbrev V (A J R : Type) [Zero R] := Words.Space R A J
abbrev Chains (A J R : Type) [Zero R] := Cube A (V A J R)

lemma on_words {M : Type} [AddCommGroup M] [Module R M]
    {T U : V A J R →ₗ[R] M} (h : ∀ w, T (Words.word R w) = U (Words.word R w)) :
    T = U := by
  apply Finsupp.lhom_ext
  intro w r
  have he : Finsupp.single w r = r • Words.word R w := by
    rw [Words.word,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,h,map_smul]

def pin (R : Type) [CommRing R] (c : J) (i : A) : Module.End R (V A J R) :=
  Finsupp.linearCombination R (fun w => Words.word R (Function.update w i c))

def pick (R : Type) [CommRing R] (c j : J) (i : A) : Module.End R (V A J R) :=
  Finsupp.linearCombination R fun w : A → J =>
    if w i = j then Words.word R (Function.update w i c) else 0

lemma pin_word (R : Type) [CommRing R] (c : J) (i : A) (w : A → J) :
    pin R c i (Words.word R w) = Words.word R (Function.update w i c) :=
  Tate.lc_unit _ _

lemma pin_fixed (R : Type) [CommRing R] {c : J} {i : A} {w : A → J} (h : w i = c) :
    pin R c i (Words.word R w) = Words.word R w := by
  rw [pin_word,Function.update_eq_self_iff.mpr h.symm]

lemma pick_word (R : Type) [CommRing R] (c j : J) (i : A) (w : A → J) :
    pick R c j i (Words.word R w) =
      if w i = j then Words.word R (Function.update w i c) else 0 :=
  Tate.lc_unit _ _

variable [Fintype J] (v : J → R) (c j : J)

def edge (i : A) : Module.End R (V A J R) :=
  Finsupp.linearCombination R (Words.relation v i)

lemma edge_word (i : A) (w : A → J) :
    edge v i (Words.word R w) = Words.relation v i w := Tate.lc_unit _ _

lemma commute {i k : A} (h : i ≠ k) : edge v i * edge v k = edge v k * edge v i := by
  apply on_words
  intro w
  simp only [mul_apply_eq_comp,edge_word,Words.relation,map_sum,map_smul,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [Function.update_comm h.symm,smul_comm]

lemma pick_edge (i : A) :
    pick R c j i * edge v i = v j • pin R c i := by
  apply on_words
  intro w
  rw [mul_apply_eq_comp,edge_word,Words.relation,map_sum,LinearMap.smul_apply,pin_word]
  simp only [map_smul,pick_word,Function.update_self,Function.update_idem]
  rw [sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro k _ hk
    rw [ite_eq_right hk,smul_zero]
  · simp

lemma edge_pick (i : A) :
    edge v i * pick R c j i = Words.correction v j i := by
  apply on_words
  intro w
  rw [mul_apply_eq_comp,pick_word,Words.correction_word]
  split
  · rw [edge_word]
    simp only [Words.relation,Function.update_idem]
  · rw [map_zero]

lemma pick_other {i k : A} (h : i ≠ k) :
    pick R c j i * edge v k = edge v k * pick R c j i := by
  apply on_words
  intro w
  rw [mul_apply_eq_comp,mul_apply_eq_comp,edge_word,pick_word,Words.relation,map_sum]
  by_cases hw : w i = j
  · rw [ite_eq_left hw,edge_word,Words.relation]
    apply sum_congr rfl
    intro l _
    rw [map_smul,pick_word,Function.update_of_ne h,ite_eq_left hw,Function.update_comm h.symm]
  · simp [map_smul,pick_word,Function.update_of_ne h,hw]

lemma correction_pin {i k : A} (h : i ≠ k) :
    pin R c k * Words.correction v j i = Words.correction v j i * pin R c k := by
  apply on_words
  intro w
  rw [mul_apply_eq_comp,mul_apply_eq_comp,Words.correction_word,pin_word,
    Words.correction_word,Function.update_of_ne h]
  split
  · rw [Words.relation,map_sum,Words.relation]
    apply sum_congr rfl
    intro l _
    rw [map_smul,pin_word,Function.update_comm h]
  · rw [map_zero]

variable [LinearOrder A] [Fintype A]

def D : Module.End R (Chains A J R) := Tensor.diff (edge v)

lemma square (x : Chains A J R) : D v (D v x) = 0 :=
  LinearMap.congr_fun (Tensor.square (edge v) (fun _ _ h => commute v h)) x

def H (i : A) : Module.End R (Chains A J R) :=
  coeff A (pick R c j i) * put R (V A J R) i

lemma commute_cut (f g : Module.End R (V A J R)) (i k : A) :
    coeff A f * cut R (V A J R) k * (coeff A g * put R (V A J R) i) =
      coeff A (f*g) * (cut R (V A J R) k * put R (V A J R) i) := by
  rw [map_mul,← mul_assoc,mul_assoc (coeff A f) (cut R _ k),← coeff_cut,
    ← mul_assoc,mul_assoc]

lemma commute_put (f g : Module.End R (V A J R)) (i k : A) :
    coeff A f * put R (V A J R) i * (coeff A g * cut R (V A J R) k) =
      coeff A (f*g) * (put R (V A J R) i * cut R (V A J R) k) := by
  rw [map_mul,← mul_assoc,mul_assoc (coeff A f) (put R _ i),← coeff_put,
    ← mul_assoc,mul_assoc]

lemma identity (i : A) :
    D v * H (R := R) c j i + H c j i * D v =
      coeff A (Words.correction v j i) * (cut R (V A J R) i * put R _ i) +
      coeff A (v j • pin R c i) * (put R (V A J R) i * cut R _ i) := by
  rw [D,Tensor.diff,H,sum_mul,mul_sum,← sum_add_distrib,sum_eq_single i]
  · rw [commute_cut,commute_put,edge_pick,pick_edge]
  · intro k _ hk
    rw [commute_cut,commute_put,pick_other v c j (Ne.symm hk),← mul_add,
      cut_put_ne R _ k i hk,mul_zero]
  · simp

lemma homotopy_slot (i : A) (x : Chains A J R) (hx : D v x = 0) (s : Finset A) :
    D v (H c j i x) s =
      if i ∈ s then v j • pin R c i (x s) else Words.correction v j i (x s) := by
  have he := congrFun (LinearMap.congr_fun (identity v c j i) x) s
  rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,hx,map_zero,add_zero] at he
  have ht := congrFun (LinearMap.congr_fun (cut_put_same R (V A J R) i) x) s
  rw [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    one_apply_eq_self] at ht
  rw [he]
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,coeff_apply,LinearMap.smul_apply]
  by_cases hi : i ∈ s
  · rw [cut_apply,ite_eq_left hi,zero_add] at ht
    rw [ite_eq_left hi,ht,cut_apply,ite_eq_left hi,map_zero,zero_add]
  · rw [put_apply,ite_eq_right hi,add_zero] at ht
    rw [ite_eq_right hi,ht,put_apply,ite_eq_right hi,map_zero,smul_zero,add_zero]

def Legal (c : J) (x : Chains A J R) : Prop :=
  ∀ s, ∀ i ∈ s, pin R c i (x s) = x s

lemma kill_subset (T : Finset A) (x : Chains A J R)
    (hx : D v x = 0) (hg : Legal c x) (h0 : x ∅ = 0)
    (ht : ∀ s, x s ≠ 0 → s ⊆ T) :
    ∃ y, D v y = v j ^ T.card • x := by
  induction T using Finset.induction_on generalizing x with
  | empty =>
    have he : x = 0 := by
      funext s
      by_contra hn
      rw [subset_empty.mp (ht s hn)] at hn
      exact hn h0
    exact ⟨0,by rw [he,map_zero,smul_zero]⟩
  | @insert i T hi ih =>
    let z := v j • x - D v (H c j i x)
    have hz (s : Finset A) :
        z s = if i ∈ s then 0 else Words.eliminate v j i (x s) := by
      change (v j • x - D v (H c j i x)) s = _
      rw [Pi.sub_apply,Pi.smul_apply,homotopy_slot v c j i x hx]
      split
      · rename_i h
        rw [hg s i h,sub_self]
      · rfl
    have hd : D v z = 0 := by
      unfold z
      rw [map_sub,map_smul,hx,square,smul_zero,sub_zero]
    have hleg : Legal c z := by
      intro s k hk
      rw [hz]
      split
      · rw [map_zero]
      · rename_i hn
        have hne : i ≠ k := by rintro rfl; exact hn hk
        have he := LinearMap.congr_fun (correction_pin v c j hne) (x s)
        rw [mul_apply_eq_comp,mul_apply_eq_comp,hg s k hk] at he
        rw [Words.eliminate_apply,map_sub,map_smul,he,hg s k hk]
    have hempty : z ∅ = 0 := by rw [hz,ite_eq_right (notMem_empty _),h0,map_zero]
    have hs : ∀ s, z s ≠ 0 → s ⊆ T := by
      intro s hn
      have h : i ∉ s := by
        intro h
        exact hn (by rw [hz,ite_eq_left h])
      have hne : x s ≠ 0 := by
        intro he
        exact hn (by rw [hz,ite_eq_right h,he,map_zero])
      intro k hk
      exact (mem_insert.mp (ht s hne hk)).resolve_left (by rintro rfl; exact h hk)
    obtain ⟨y,hy⟩ := ih z hd hleg hempty hs
    refine ⟨y + v j ^ T.card • H c j i x,?_⟩
    rw [map_add,hy,map_smul,card_insert_of_notMem hi,pow_succ,mul_smul,← smul_add]
    unfold z
    rw [sub_add_cancel]

theorem kill_positive (x : Chains A J R) (hx : D v x = 0) (hg : Legal c x) (h0 : x ∅ = 0) :
    ∃ y, D v y = v j ^ Fintype.card A • x := by
  simpa only [card_univ] using kill_subset v c j univ x hx hg h0 (fun _ _ => subset_univ _)

lemma bottom_mem (x : Chains A J R) : D v x ∅ ∈ Words.relations A v := by
  rw [D,Tensor.component]
  apply Submodule.sum_mem
  intro i _
  rw [ite_eq_right (notMem_empty _)]
  apply Submodule.smul_mem
  generalize x (insert i ∅) = z
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add u z hu hz => rw [map_add]; exact Submodule.add_mem _ hu hz
  | single w a =>
    have he : Finsupp.single w a = a • Words.word R w := by
      rw [Words.word,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,edge_word]
    exact Submodule.smul_mem _ _ (Words.relation_mem v i w)

lemma bottom_range {z : V A J R} (hz : z ∈ Words.relations A v) :
    ∃ y : Chains A J R, ∀ s, D v y s = if s = ∅ then z else 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,w,rfl⟩ := hz
    let y := fun s : Finset A => if s = {i} then Words.word R w else 0
    refine ⟨y,?_⟩
    intro s
    rw [D,Tensor.component]
    by_cases h : s = ∅
    · subst s
      simp [parity,y,edge_word]
      rw [sum_eq_single i]
      · simp [edge_word]
      · intro l _ hl
        rw [ite_eq_right hl,map_zero]
      · simp
    rw [ite_eq_right h]
    apply sum_eq_zero
    intro k _
    split
    · rfl
    · rename_i hk
      have hn : insert k s ≠ {i} := by
        intro he
        have ha := congrArg Finset.card he
        rw [card_insert_of_notMem hk,card_singleton] at ha
        exact h (card_eq_zero.mp (by omega))
      rw [show y (insert k s) = 0 from ite_eq_right hn,map_zero,smul_zero]
  | zero => exact ⟨0,fun s => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨w,hw⟩ := hy
    refine ⟨u+w,fun s => ?_⟩
    rw [map_add,Pi.add_apply,hu,hw]
    split <;> simp
  | smul a x _ hx =>
    obtain ⟨u,hu⟩ := hx
    refine ⟨a • u,fun s => ?_⟩
    rw [map_smul,Pi.smul_apply,hu]
    split <;> simp

theorem kill_ground [IsDomain R] (hc : v c ≠ 0) (x : Chains A J R)
    (hx : ∀ s, s ≠ ∅ → x s = 0) (hw : Words.chart A v c (x ∅) = 0) :
    ∃ y, D v y = v j ^ Fintype.card A • x := by
  have hh : v j ^ Fintype.card A • x ∅ ∈ Words.relations A v := by
    have hu : Words.augment A v c ((Words.relations A v).mkQ (x ∅)) = 0 :=
      Subtype.ext hw
    have he := Words.all_charts v c hc hu j
    rwa [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨y,hy⟩ := bottom_range v hh
  refine ⟨y,?_⟩
  funext s
  rw [hy,Pi.smul_apply]
  split
  · rename_i hs
    rw [hs]
  · rename_i hs
    rw [hx s hs,smul_zero]

end GpFruit.Rank.Ordered
end
end

section
open Finset MvPolynomial GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Ordered

variable {A J R K : Type} [LinearOrder A] [Fintype A] [Fintype J] [CommRing R]

def select (n : ℕ) : Module.End R (Chains A J R) where
  toFun x s := if s.card = n then x s else 0
  map_add' x y := by funext s; by_cases h : s.card = n <;> simp [h]
  map_smul' a x := by funext s; by_cases h : s.card = n <;> simp [h]

lemma select_apply (n : ℕ) (x : Chains A J R) (s : Finset A) :
    select n x s = if s.card = n then x s else 0 := rfl

lemma select_twice (n : ℕ) (x : Chains A J R) : select n (select n x) = select n x := by
  funext s
  by_cases hs : s.card = n <;> simp [select_apply,hs]

lemma select_zero (v : J → R) (x : Chains A J R) : D v (select 0 x) = 0 := by
  funext s
  rw [D,Tensor.component]
  apply sum_eq_zero
  intro i _
  split
  · rfl
  · rename_i hi
    rw [select_apply,card_insert_of_notMem hi,ite_eq_right (Nat.succ_ne_zero _),map_zero,smul_zero]

lemma select_step (v : J → R) (n : ℕ) (x : Chains A J R) :
    D v (select (n+1) x) = select n (D v x) := by
  funext s
  rw [select_apply,D,Tensor.component,Tensor.component]
  by_cases hs : s.card = n
  · rw [ite_eq_left hs]
    apply sum_congr rfl
    intro i _
    split
    · rfl
    · rename_i hi
      rw [select_apply,card_insert_of_notMem hi,hs,ite_eq_left rfl]
  rw [ite_eq_right hs]
  apply sum_eq_zero
  intro i _
  split
  · rfl
  · rename_i hi
    rw [select_apply,card_insert_of_notMem hi,ite_eq_right (by omega),map_zero,smul_zero]

/- The projection includes identification of all dummy letters at
relation positions. Only its height-independent properties enter the
depth argument. -/
structure Mark (A : Type) [LinearOrder A] [Fintype A] (v : J → R) (c : J) (L : ℕ) where
  act : Module.End R (Chains A J R)
  idem : ∀ x, act (act x) = act x
  legal : ∀ x, Legal c (act x)
  grade : ∀ i x, act (select i x) = select i (act x)
  chain : ∀ x, D v (act x) = act (D v x)
  stop : ∀ i, L < i → ∀ x, select i (act x) = 0

namespace Mark

variable {v : J → R} {c : J} {L : ℕ} (P : Mark A v c L)

def augmented : Depth.Augmented R (Chains A J R) (V A J R) L where
  d := D v
  W := (Words.chart A v c).comp (LinearMap.proj ∅)
  C i := (select i).comp P.act
  idem i x := by simp only [LinearMap.comp_apply,P.grade,P.idem,select_twice]
  square := square v
  zero x := LinearMap.mem_ker.mp (Words.chart_relations v c (bottom_mem v x))
  ground x := select_zero v (P.act x)
  above i x := by
    change Words.chart A v c (select (i+1) (P.act x) ∅) = 0
    rw [select_apply,card_empty,ite_eq_right (Nat.succ_ne_zero i).symm,map_zero]
  chain i x := by rw [LinearMap.comp_apply,LinearMap.comp_apply,select_step,P.chain]
  stop := P.stop

theorem kill [IsDomain R] (hc : v c ≠ 0) (j : J) :
    P.augmented.Killed (v j ^ Fintype.card A) := by
  intro i x hx hd hw
  change select i (P.act x) = x at hx
  cases i with
  | zero =>
    apply kill_ground v c j hc x _ hw
    intro s hs
    exact (congrFun hx s).symm.trans (ite_eq_right ((card_pos.mpr (nonempty_iff_ne_empty.mpr hs)).ne'))
  | succ n =>
    have hp : P.act x = x := by
      have hh := congrArg P.act hx
      rw [P.grade,P.idem,hx] at hh
      exact hh.symm
    apply kill_positive v c j x hd
    · rw [← hp]
      exact P.legal x
    · have h := congrFun hx ∅
      rw [select_apply,card_empty,ite_eq_right (Nat.succ_ne_zero n).symm] at h
      exact h.symm

variable [Field K]

theorem resolved (P : Mark A (X : J → MvPolynomial J K) c L)
    (hl : L+1 ≤ Fintype.card J) (i : ℕ) (x : Chains A J (MvPolynomial J K))
    (hp : P.act x = x) (hi : select i x = x) (hd : D X x = 0)
    (hw : Words.chart A X c (x ∅) = 0) :
    ∃ y : Chains A J (MvPolynomial J K),
      P.act y = y ∧ select (i+1) y = y ∧ D X y = x := by
  have hh : P.augmented.C i x = x := by
    change select i (P.act x) = x
    rw [hp,hi]
  obtain ⟨y,hy,he⟩ := P.augmented.resolved hl (Fintype.card A) (P.kill (X_ne_zero _))
    i x hh hd hw
  change select (i+1) (P.act y) = y at hy
  refine ⟨y,?_,?_,he⟩
  · have h := congrArg P.act hy
    rw [P.grade,P.idem,hy] at h
    exact h.symm
  · have h := congrArg (select (i+1)) hy
    rw [select_twice,hy] at h
    exact h.symm

theorem positive (P : Mark A (X : J → MvPolynomial J K) c L)
    (hl : L+1 ≤ Fintype.card J) (i : ℕ) (x : Chains A J (MvPolynomial J K))
    (hp : P.act x = x) (hi : select (i+1) x = x) (hd : D X x = 0) :
    ∃ y : Chains A J (MvPolynomial J K),
      P.act y = y ∧ select (i+2) y = y ∧ D X y = x := by
  apply P.resolved hl (i+1) x hp hi hd
  have h := congrFun hi ∅
  rw [select_apply,card_empty,ite_eq_right (Nat.succ_ne_zero i).symm] at h
  rw [← h,map_zero]

theorem kernel (P : Mark A (X : J → MvPolynomial J K) c L)
    (hl : L+1 ≤ Fintype.card J) (x : Chains A J (MvPolynomial J K))
    (hp : P.act x = x) (hi : select 0 x = x) :
    Words.chart A X c (x ∅) = 0 ↔
      ∃ y : Chains A J (MvPolynomial J K),
        P.act y = y ∧ select 1 y = y ∧ D X y = x := by
  constructor
  · intro hw
    apply P.resolved hl 0 x hp hi _ hw
    exact (congrArg (D X) hi).symm.trans (select_zero X x)
  · rintro ⟨y,_,_,rfl⟩
    exact LinearMap.mem_ker.mp (Words.chart_relations X c (bottom_mem X y))

end Mark
end GpFruit.Rank.Ordered
end
end
end

/- RankFlags -/
section
section
open Finset Equiv GpFruit.Word.Slots GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Ordered

variable {A J R : Type} [Fintype A] [CommRing R]

/- At an odd position the stored letter is a placeholder. All input
letters collapse to the same placeholder, as in the padded relation. -/
def fill (c : J) (s : Finset A) (w : A → J) : A → J :=
  fun i => if i ∈ s then c else w i

def mapWord (R : Type) [CommRing R] (f : (A → J) → A → J) :
    Module.End R (V A J R) := Finsupp.linearCombination R (fun w => Words.word R (f w))

lemma map_word (R : Type) [CommRing R] (f : (A → J) → A → J) (w : A → J) :
    mapWord R f (Words.word R w) = Words.word R (f w) := Tate.lc_unit _ _

def turn (π : Perm A) (c : J) (s : Finset A) (w : A → J) :=
  fill c s w ∘ π.symm

lemma turn_at (π : Perm A) (c : J) (s : Finset A) (w : A → J) (i : A) :
    turn π c s w (π i) = if i ∈ s then c else w i := by simp [turn,fill]

lemma turn_twice [LinearOrder A] (π ρ : Perm A) (c : J) (s : Finset A) (w : A → J) :
    turn π c (s.image ρ) (turn ρ c s w) = turn (π*ρ) c s w := by
  funext k
  obtain ⟨i,rfl⟩ := (π*ρ).surjective k
  rw [turn_at,Perm.mul_apply,turn_at,turn_at,← Tensor.send_image]
  by_cases hi : i ∈ s <;> simp [Digits.mem_send,hi]

lemma turn_insert (π : Perm A) (c : J) {i : A} {s : Finset A} (hi : i ∉ s)
    (t : Finset A) (ht : ∀ k, k ∈ t ↔ k = i ∨ k ∈ s) (w : A → J) (j : J) :
    Function.update (turn π c t w) (π i) j =
      turn π c s (Function.update w i j) := by
  funext k
  obtain ⟨l,rfl⟩ := π.surjective k
  by_cases hl : l = i
  · subst l
    rw [Function.update_self,turn_at,ite_eq_right hi,Function.update_self]
  rw [Function.update_of_ne (π.injective.ne hl),turn_at,turn_at,Function.update_of_ne hl]
  simp [ht,hl]

variable [LinearOrder A]

def spin (R : Type) [CommRing R] (π : Perm A) (c : J) : Module.End R (Chains A J R) where
  toFun := Tensor.permute π (fun s => mapWord R (turn π c s))
  map_add' x y := by
    funext s
    simp only [Tensor.permute,Pi.add_apply,map_add,smul_add]
  map_smul' a x := by
    funext s
    simp only [Tensor.permute,Pi.smul_apply,map_smul,RingHom.id_apply]
    exact smul_comm _ _ _

lemma spin_at (π : Perm A) (c : J) (x : Chains A J R) (s : Finset A) :
    spin R π c x (s.image π) =
      Silent.Tate.twist R π s • mapWord R (turn π c s) (x s) :=
  Tensor.permute_at π (fun t => mapWord R (turn π c t)) x s

lemma spin_mul (π ρ : Perm A) (c : J) (x : Chains A J R) :
    spin R π c (spin R ρ c x) = spin R (π*ρ) c x := by
  funext u
  have hinv (φ : Perm A) : (u.image φ.symm).image φ = u := by
    simp [image_image,Function.comp_def]
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image (π*ρ) = u :=
    ⟨u.image (π*ρ).symm,hinv _⟩
  have he : s.image (π*ρ) = (s.image ρ).image π := by rw [image_image]; rfl
  have hh : mapWord R (turn π c (s.image ρ)) * mapWord R (turn ρ c s) =
      mapWord R (turn (π*ρ) c s) := by
    apply on_words
    intro w
    rw [mul_apply_eq_comp,map_word,map_word,map_word,turn_twice]
  rw [spin_at (π*ρ),he,spin_at,spin_at,map_smul,smul_smul,Digits.twist_mul,
    Tensor.send_image,mul_comm,← hh,mul_apply_eq_comp]

lemma spin_legal (π : Perm A) (c : J) (x : Chains A J R) :
    Legal c (spin R π c x) := by
  intro u i hi
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image π = u :=
    ⟨u.image π.symm,by simp [image_image,Function.comp_def]⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have he : pin R c (π k) * mapWord R (turn π c s) = mapWord R (turn π c s) := by
    apply on_words
    intro w
    rw [mul_apply_eq_comp,map_word]
    exact pin_fixed R (by rw [turn_at,ite_eq_left hk])
  rw [spin_at,map_smul]
  exact congrArg (Silent.Tate.twist R π s • ·) (LinearMap.congr_fun he (x s))

lemma spin_grade [Fintype J] (π : Perm A) (c : J) (n : ℕ) (x : Chains A J R) :
    spin R π c (select n x) = select n (spin R π c x) := by
  funext u
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image π = u :=
    ⟨u.image π.symm,by simp [image_image,Function.comp_def]⟩
  rw [select_apply,spin_at,spin_at,select_apply,card_image_of_injective _ π.injective]
  split <;> simp

lemma spin_chain [Fintype J] (π : Perm A) (c : J) (v : J → R) (x : Chains A J R) :
    D v (spin R π c x) = spin R π c (D v x) := by
  refine Tensor.chain π (edge v) (fun s => mapWord R (turn π c s)) ?_ x
  intro s i hi z
  have he : edge v (π i) * mapWord R (turn π c (insert i s)) =
      mapWord R (turn π c s) * edge v i := by
    apply on_words
    intro w
    rw [mul_apply_eq_comp,mul_apply_eq_comp,map_word,edge_word,edge_word]
    simp only [Words.relation,map_sum,map_smul,map_word]
    apply sum_congr rfl
    intro a _
    exact congrArg (fun z => v a • Words.word R z)
      (turn_insert π c hi (insert i s) (fun k => mem_insert) w a)
  exact LinearMap.congr_fun he z

variable {d k : ℕ} (e : A ≃ Fin d ⊕ Fin k) (c : J)

def sign (R : Type) [CommRing R] (g : Rows d k) : R := ((Perm.sign g.1 : ℤ) : R)

def act (R : Type) [CommRing R] (e : A ≃ Fin d ⊕ Fin k) (c : J) (g : Rows d k) :
    Module.End R (Chains A J R) := sign R g • spin R (perm e g) c

lemma act_mul (g h : Rows d k) (x : Chains A J R) :
    act R e c g (act R e c h x) = act R e c (g*h) x := by
  simp only [act,sign,LinearMap.smul_apply,map_smul,smul_smul,spin_mul,perm_mul,Prod.fst_mul,
    Perm.sign_mul,Units.val_mul,Int.cast_mul]
  rw [mul_comm]

variable {K : Type} [Field K] [CharZero K]
open MvPolynomial

def avg (K : Type) [Field K] (e : A ≃ Fin d ⊕ Fin k) (c : J) :
    Module.End (MvPolynomial J K) (Chains A J (MvPolynomial J K)) :=
  C (σ := J) (Fintype.card (Rows d k) : K)⁻¹ • ∑ g, act (MvPolynomial J K) e c g

lemma avg_apply (x : Chains A J (MvPolynomial J K)) :
    avg K e c x = C (σ := J) (Fintype.card (Rows d k) : K)⁻¹ • ∑ g, act (MvPolynomial J K) e c g x := by
  rw [avg,LinearMap.smul_apply,LinearMap.sum_apply]

lemma fixed (g : Rows d k) (x : Chains A J (MvPolynomial J K)) :
    act _ e c g (avg K e c x) = avg K e c x := by
  rw [avg_apply,map_smul,map_sum]
  simp only [act_mul]
  exact congrArg (C (σ := J) (Fintype.card (Rows d k) : K)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => act _ e c h x))

lemma avg_idem (x : Chains A J (MvPolynomial J K)) :
    avg K e c (avg K e c x) = avg K e c x := by
  have hn : (Fintype.card (Rows d k) : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [avg_apply]
  simp only [fixed,sum_const,card_univ,← Nat.cast_smul_eq_nsmul (MvPolynomial J K),
    smul_smul,← map_natCast (C (σ := J) (R := K)),← map_mul,inv_mul_cancel₀ hn,map_one,one_smul]

lemma avg_legal (x : Chains A J (MvPolynomial J K)) :
    Legal c (avg K e c x) := by
  intro s i hi
  rw [avg_apply,Pi.smul_apply,Finset.sum_apply,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [act,LinearMap.smul_apply,Pi.smul_apply,map_smul,spin_legal _ c x s i hi]

lemma avg_grade [Fintype J] (n : ℕ) (x : Chains A J (MvPolynomial J K)) :
    avg K e c (select n x) = select n (avg K e c x) := by
  simp only [avg_apply,map_smul,map_sum,act,LinearMap.smul_apply,spin_grade]

lemma avg_chain [Fintype J] (x : Chains A J (MvPolynomial J K)) :
    D X (avg K e c x) = avg K e c (D X x) := by
  simp only [avg_apply,map_smul,map_sum,act,LinearMap.smul_apply,spin_chain]

end GpFruit.Rank.Ordered
end
end

section
open Finset Equiv MvPolynomial GpFruit.Word.Slots GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Ordered

variable {A B K R : Type} [Fintype A] [LinearOrder A] [Fintype B] [CommRing R]
    {d k l : ℕ}

def slot (R : Type) [CommRing R] (s : Finset A) (w : A → Option B) :
    Chains A (Option B) R := Pi.single s (Words.word R w)

lemma slot_apply (s t : Finset A) (w : A → Option B) : slot R s w t =
    if t = s then Words.word R w else 0 := by
  simp [slot,Pi.single_apply]

lemma spin_slot (R : Type) [CommRing R] (π : Perm A) (s : Finset A) (w : A → Option B) :
    spin R π none (slot R s w) =
      Silent.Tate.twist R π s • slot R (Digits.send π s) (turn π none s w) := by
  funext t
  obtain ⟨u,rfl⟩ : ∃ u : Finset A, u.image π = t :=
    ⟨t.image π.symm,by simp [image_image,Function.comp_def]⟩
  rw [spin_at,slot_apply,Pi.smul_apply,slot_apply,Tensor.send_image]
  by_cases hu : u = s
  · subst u
    rw [ite_eq_left rfl,ite_eq_left rfl,map_word]
  have h : u.image π ≠ s.image π := by
    intro he
    apply hu
    ext i
    rw [← Tensor.send_image,← Tensor.send_image] at he
    rw [← Digits.mem_send π _ i,he,Digits.mem_send]
  rw [ite_eq_right h,ite_eq_right hu,map_zero,smul_zero,smul_zero]

def encoded (s : Finset A) (w : A → Option B) :
    Word.Slots.Relation A B s.card s.card where
  s := s
  letter := fill none s w
  v := 0
  size := rfl
  forced i hi := by simp [fill,hi]
  height := by simp

variable [Field K] [CharZero K] (e : A ≃ Fin d ⊕ Fin k)

def expand (K : Type) [Field K] (x : Word.Slots.Relation A B l l) :
    Chains A (Option B) (MvPolynomial (Option B) K) :=
  slot _ x.s x.letter

lemma from_flag (K : Type) [Field K] (s : Finset A) (w : A → Option B) (g : Rows d k) :
    act (MvPolynomial (Option B) K) e none g (slot _ s w) =
      C (σ := Option B) (char K g * Silent.Tate.twist K (perm e g) s) •
        expand K (Word.Slots.relabel (perm e g) (encoded s w)) := by
  rw [act,LinearMap.smul_apply,spin_slot,smul_smul,map_mul]
  simp only [sign,char,map_intCast,Silent.Tate.twist,map_prod,apply_ite C,map_neg,map_one]
  rfl

theorem high_slot (s : Finset A) (w : A → Option B) (h : d+1 < s.card) :
    avg K e none (slot (MvPolynomial (Option B) K) s w) = 0 := by
  let Q := relationAction K e B s.card s.card
  let F : (Word.Slots.Relation A B s.card s.card → K) →ₗ[K]
      Chains A (Option B) (MvPolynomial (Option B) K) :=
    (Pi.basisFun K _).constr K (expand K)
  have hf (x : Word.Slots.Relation A B s.card s.card) :
      F (Pi.single x 1) = expand K x := by
    have he := (Pi.basisFun K (Word.Slots.Relation A B s.card s.card)).constr_basis K (expand K) x
    simpa only [Pi.basisFun_apply] using he
  have hh (g : Rows d k) :
      F (Q.push g (Pi.single (encoded s w) 1)) =
        act (MvPolynomial (Option B) K) e none g (slot _ s w) := by
    rw [show Q = relationAction K e B s.card s.card from rfl,
      relation_single,map_smul,hf,from_flag e K]
    exact (IsScalarTower.algebraMap_smul (MvPolynomial (Option B) K)
      (char K g * Silent.Tate.twist K (perm e g) s) _).symm
  have he := congrArg F (LinearMap.congr_fun
    (relation_top K e B _ _ h) (Pi.single (encoded s w) 1))
  change F (Q.project (Pi.single (encoded s w) 1)) = F 0 at he
  rw [Q.project_apply,map_smul,map_sum,map_zero] at he
  simp only [hh] at he
  rw [avg_apply]
  exact (IsScalarTower.algebraMap_smul (MvPolynomial (Option B) K)
    (Fintype.card (Rows d k) : K)⁻¹ _).trans he

lemma above_bound (i : ℕ) (hi : d+1 < i)
    (x : Chains A (Option B) (MvPolynomial (Option B) K)) :
    select i (avg K e none x) = 0 := by
  rw [← avg_grade]
  let z := select i x
  have he : z = ∑ s, Pi.single s (z s) := by
    funext u
    simp [Finset.sum_apply,Pi.single_apply]
  change avg K e none z = 0
  rw [he,map_sum]
  apply sum_eq_zero
  intro s _
  by_cases hs : s.card = i
  · have hu : d+1 < s.card := hs.symm ▸ hi
    generalize z s = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [Pi.single_add,map_add,hv,hw,add_zero]
    | single w a =>
      have hh : (Pi.single s (Finsupp.single w a) : Chains A (Option B) (MvPolynomial (Option B) K)) = a • slot (MvPolynomial (Option B) K) s w := by
        funext t
        rw [Pi.single_apply,Pi.smul_apply,slot_apply]
        split
        · rw [Words.word,Finsupp.smul_single,smul_eq_mul,mul_one]
        · rw [smul_zero]
      rw [hh,map_smul,high_slot e s w hu,smul_zero]
  have hz : z s = 0 := ite_eq_right hs
  simp [hz]

def marking (K : Type) [Field K] [CharZero K] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] :
    Mark A (X : Option B → MvPolynomial (Option B) K) none (d+1) where
  act := avg K e none
  idem := avg_idem e none
  legal := avg_legal e none
  grade := avg_grade e none
  chain := avg_chain e none
  stop := above_bound e

theorem projected_exact (hd : d < Fintype.card B) (i : ℕ)
    (x : Chains A (Option B) (MvPolynomial (Option B) K))
    (hp : avg K e none x = x) (hi : select i x = x) (hx : D X x = 0)
    (hw : Words.chart A X none (x ∅) = 0) :
    ∃ y : Chains A (Option B) (MvPolynomial (Option B) K),
      avg K e none y = y ∧ select (i+1) y = y ∧ D X y = x :=
  (marking K e B).resolved (by rw [Fintype.card_option]; omega) i x hp hi hx hw

/-

On the ground face the chosen section of the quotient need not
respect the group. The kernel of the chart is nevertheless stable.
Clear one common denominator before averaging and cancel it afterwards.
-/
theorem avg_ground (x : Chains A (Option B) (MvPolynomial (Option B) K))
    (hw : Words.chart A X none (x ∅) = 0) :
    Words.chart A X none (avg K e none x ∅) = 0 := by
  have hc : (X none : MvPolynomial (Option B) K) ≠ 0 := X_ne_zero _
  obtain ⟨y,hy⟩ := kill_ground X none none hc (select 0 x)
    (fun s hs => by simp [select_apply,hs]) (by simpa [select_apply] using hw)
  have h := LinearMap.mem_ker.mp (Words.chart_relations X none (bottom_mem X (avg K e none y)))
  rw [avg_chain,hy,map_smul,avg_grade,Pi.smul_apply,select_apply,card_empty,ite_eq_left rfl,
    map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc)

theorem avg_boundary (hd : d < Fintype.card B)
    (x : Chains A (Option B) (MvPolynomial (Option B) K)) (hx : D X x = 0)
    (hw : Words.chart A X none (x ∅) = 0) :
    ∃ y, D X y = avg K e none x := by
  let z := avg K e none x
  have hp : avg K e none z = z := avg_idem e none x
  have hz : D X z = 0 := by unfold z; rw [avg_chain,hx,map_zero]
  have he (i : ℕ) : ∃ y, D X y = select i z := by
    have h₁ : D X (select i z) = 0 := by
      cases i with
      | zero => exact select_zero X z
      | succ n => rw [select_step,hz,map_zero]
    have h₂ : Words.chart A X none (select i z ∅) = 0 := by
      rw [select_apply]
      split
      · exact avg_ground e x hw
      · rw [map_zero]
    obtain ⟨y,_,_,hy⟩ := projected_exact e hd i (select i z)
      (by rw [avg_grade,hp]) (select_twice i z) h₁ h₂
    exact ⟨y,hy⟩
  choose y hy using he
  refine ⟨∑ i ∈ range (Fintype.card A + 1), y i,?_⟩
  rw [map_sum]
  simp_rw [hy]
  funext s
  rw [Finset.sum_apply,sum_eq_single_of_mem s.card (mem_range.mpr
    (Nat.lt_succ_of_le (card_le_univ s)))]
  · exact ite_eq_left rfl
  · intro i _ hi
    exact ite_eq_right hi.symm

end GpFruit.Rank.Ordered
end
end
end

/- RankFaces -/
section
section
open Finset GammaDwork GpFruit.Fiber GpFruit.Silent.Tate
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A B E J : Type} [LinearOrder A] [Fintype A]

abbrev Total (p : ℕ) [Fact p.Prime] (A J : Type) := Faces p A (A → J) J

def extract (x : Faces p A E J) : Finset A → Coeffs p E J := fun s => get s x

lemma put_get (x : Faces p A E J) : ∑ s, put s (get s x) = x := by
  have h : (∑ s : Finset A, (put s).comp (get s)) =
      ContinuousLinearMap.id ℂ_[p] (Faces p A E J) := by
    apply ext_put
    intro t z
    rw [ContinuousLinearMap.sum_apply,sum_eq_single t]
    · rw [ContinuousLinearMap.comp_apply,get_put,ContinuousLinearMap.id_apply]
    · intro s _ hs
      rw [ContinuousLinearMap.comp_apply,get_put_ne hs,map_zero]
    · simp
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using DFunLike.congr_fun h x

lemma ext {x y : Faces p A E J} (h : ∀ s : Finset A, get s x = get s y) : x = y := by
  exact (put_get x).symm.trans ((sum_congr rfl fun s _ => congrArg (put s) (h s)).trans (put_get y))

lemma get_signed (σ : Equiv.Perm A) (T : Finset A → Operator p E J)
    (s : Finset A) (x : Faces p A E J) :
    get (s.image σ) (Silent.Tate.signed σ T x) = twist ℂ_[p] σ s • T s (get s x) := by
  have h : (get (s.image σ)).comp (Silent.Tate.signed σ T) =
      twist ℂ_[p] σ s • (T s).comp (get s) := by
    apply ext_put
    intro t z
    rw [ContinuousLinearMap.comp_apply,signed_put,Tensor.send_image,map_smul,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
    by_cases ht : s = t
    · subst t
      rw [get_put,get_put]
    have hn : s.image σ ≠ t.image σ := fun he => ht (Finset.image_injective σ.injective he)
    rw [get_put_ne hn,get_put_ne ht,map_zero,smul_zero,smul_zero]
  exact DFunLike.congr_fun h x

lemma extract_signed (σ : Equiv.Perm A) (T : Finset A → Operator p E J)
    (x : Faces p A E J) :
    extract (Silent.Tate.signed σ T x) = Tensor.permute σ (fun s => (T s).toLinearMap) (extract x) := by
  funext u
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image σ = u :=
    ⟨u.image σ.symm,by simp [image_image,Function.comp_def]⟩
  rw [Tensor.permute_at]
  exact get_signed σ T s x

lemma get_sign (s : Finset A) (x : Faces p A E J) :
    get s (degreeSign x) = (-1 : ℂ_[p]) ^ s.card • get s x := by
  have h : (get s).comp degreeSign =
      (-1 : ℂ_[p]) ^ s.card • (get s : Faces p A E J →L[ℂ_[p]] Coeffs p E J) := by
    apply ext_put
    intro t z
    rw [ContinuousLinearMap.comp_apply,degreeSign_put,map_smul,ContinuousLinearMap.smul_apply]
    by_cases hs : s = t
    · subst t
      rfl
    rw [get_put_ne hs,smul_zero,smul_zero]
  exact DFunLike.congr_fun h x

variable [Fintype J]

/- The differential acts on the whole padded space. At an odd slot
it forgets the input letter and inserts the vector of variables. -/
def boundary (p : ℕ) [Fact p.Prime] (A J : Type) [LinearOrder A] [Fintype A] [Fintype J] :
    Operator p (Finset A × (A → J)) J :=
  ∑ s : Finset A, (put s).comp
    (∑ i : A, if i ∈ s then 0 else
      parity ℂ_[p] i s • (Shell.insertOp p i).comp (get (insert i s)))

lemma get_boundary (x : Total p A J) (s : Finset A) :
    get s (boundary p A J x) =
      ∑ i : A, if i ∈ s then 0 else
        parity ℂ_[p] i s • Shell.insertOp p i (get (insert i s) x) := by
  rw [boundary,ContinuousLinearMap.sum_apply,map_sum,sum_eq_single s]
  · rw [ContinuousLinearMap.comp_apply,get_put,ContinuousLinearMap.sum_apply]
    apply sum_congr rfl
    intro i _
    split
    · rw [ContinuousLinearMap.zero_apply]
    · rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  · intro t _ ht
    rw [ContinuousLinearMap.comp_apply,get_put_ne ht.symm]
  · simp

theorem anti (x : Total p A J) :
    degreeSign (boundary p A J x) = -boundary p A J (degreeSign x) := by
  apply ext
  intro s
  rw [get_sign,get_boundary,map_neg,get_boundary,Finset.smul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  split
  · rw [smul_zero,neg_zero]
  · rename_i hi
    rw [get_sign,card_insert_of_notMem hi,pow_succ,mul_neg_one,neg_smul,map_neg,map_smul,
      smul_neg,neg_neg,smul_comm]

lemma boundary_ground (z : Shell.Space p A J) : boundary p A J (put ∅ z) = 0 := by
  apply ext
  intro s
  rw [get_boundary,map_zero]
  apply sum_eq_zero
  intro i _
  have hn : insert i s ≠ ∅ := by simp
  simp only [get_put_ne hn,map_zero,smul_zero,ite_self]

theorem ground_boundary (c : J) (x : Total p A J) :
    Shell.P p A c (get ∅ (boundary p A J x)) = 0 := by
  rw [get_boundary,map_sum]
  apply sum_eq_zero
  intro i _
  rw [ite_eq_right (notMem_empty _),map_smul,Shell.P_insert,smul_zero]

variable [Fintype B]

lemma extract_boundary (x : Total p A (Option B)) :
    extract (boundary p A _ x) =
      Tensor.diff (Tensor.complete p (fun _ : A => id)) (extract x) := by
  funext s
  rw [Tensor.component]
  change get s _ = _
  rw [get_boundary]
  apply sum_congr rfl
  intro i _
  rw [← rowBoundary_eq]
  rfl

theorem square (x : Total p A (Option B)) :
    boundary p A _ (boundary p A _ x) = 0 := by
  have h := LinearMap.congr_fun
    (Tensor.completed_square p (fun _ : A => @id (Option B))) (extract x)
  apply ext
  intro s
  change extract (boundary p A _ (boundary p A _ x)) s = _
  rw [extract_boundary,extract_boundary,map_zero]
  exact congrFun h s

variable {τ : Equiv.Perm (Option B)} {q : ℂ_[p]} {a : Option B → ℂ_[p]}
  {U : Operator p (Option B) (Option B)} {V : Operator p Unit (Option B)}

theorem chain (σ : Equiv.Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hu : Semilinear U τ q a) (hv : Semilinear V τ q a)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x))
    (x : Total p A (Option B)) :
    boundary p A _ (assembled σ τ hq ha U ((relation none).pad V) x) =
      assembled σ τ hq ha U ((relation none).pad V) (boundary p A _ x) := by
  have hodd := Tensor.odd_semilinear (none : Option B) hv
  rw [Tensor.odd_pad] at hodd
  let T := fun s : Finset A => onRows U ((relation none).pad V) s
  have ht (s : Finset A) (i : A) : Semilinear (T s i) τ q a := by
    unfold T onRows
    split <;> assumption
  have hc : extract (boundary p A _ (assembled σ τ hq ha U ((relation none).pad V) x)) =
      extract (assembled σ τ hq ha U ((relation none).pad V) (boundary p A _ x)) := by
    unfold assembled
    rw [extract_boundary,extract_signed,extract_signed,extract_boundary]
    apply Tensor.chain
    intro s i hi y
    have he (z) : Tensor.oneEdge p B (T (insert i s) i z) = T s i (Tensor.oneEdge p B z) := by
      simp only [T,onRows,mem_insert_self,hi,ite_true,ite_false,← Tensor.odd_pad]
      exact Tensor.single_chain _ h z
    have ho (l : A) (hl : l ≠ i) : T s l = T (insert i s) l := by simp [T,onRows,hl]
    exact DFunLike.congr_fun
      (Tensor.common_chain σ τ hq ha _ _ i (ht _) (ht _) he ho) y
  exact ext fun s => congrFun hc s

end GpFruit.Rank.Facial
end
end

section
open Finset GammaDwork Filter GpFruit.Fiber GpFruit.Silent.Tate GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A E J : Type} [LinearOrder A] [Fintype A] [Fintype J]

/- A sublevel of the *total* degree, including the relation slots. -/
def limitSet (E J : Type) [Finite E] [Finite J] (b : E → ℕ) (n : ℕ) :
    Finset (E × (J →₀ ℕ)) :=
  (show {z : E × (J →₀ ℕ) | b z.1 + z.2.degree ≤ n}.Finite from
    ((range (n+1)).finite_toSet.biUnion (fun k _ => Shell.finite_degree (E := E) (J := J) k)).subset
      (fun z hz => Set.mem_biUnion (show z.2.degree ∈ (range (n+1) : Finset ℕ) from
        mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.le_add_left _ _) hz))) rfl)).toFinset

lemma limit_mem [Finite E] (b : E → ℕ) (n : ℕ) (e : E) (m : J →₀ ℕ) :
    (e,m) ∈ limitSet E J b n ↔ b e + m.degree ≤ n := by
  rw [limitSet,Set.Finite.mem_toFinset]
  rfl

def cutoff (A J : Type) [Fintype A] [Fintype J] (n : ℕ) :=
  limitSet (Finset A × (A → J)) J (fun z => z.1.card) n

theorem cutoff_top (A J : Type) [Fintype A] [Fintype J] :
    Tendsto (cutoff A J) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  let h := fun z : (Finset A × (A → J)) × (J →₀ ℕ) => z.1.1.card + z.2.degree
  filter_upwards [eventually_ge_atTop (t.sup h)] with n hn
  rintro ⟨⟨s,e⟩,m⟩ hz
  rw [cutoff,limit_mem]
  exact le_trans (le_sup (f := h) hz) hn

def blockCut (p : ℕ) [Fact p.Prime] (n : ℕ) (s : Finset A) : Operator p (A → J) J :=
  truncProj (limitSet (A → J) J (fun _ => s.card) n)

lemma trunc_basis (t : Finset (E × (J →₀ ℕ))) (e : E) (m : J →₀ ℕ) :
    truncProj t (basis p e m) = if (e,m) ∈ t then basis p e m else 0 := by
  apply WeightedC0.ext
  rintro ⟨f,u⟩
  rw [truncProj_apply,basis_apply]
  by_cases h : f = e ∧ u = m
  · obtain ⟨rfl,rfl⟩ := h
    split <;> simp [basis_apply]
  by_cases ha : (f,u) ∈ t <;> by_cases hb : (e,m) ∈ t <;>
    simp [ha,hb,basis_apply,h]

lemma cut_basis (n : ℕ) (s : Finset A) (e : A → J) (m : J →₀ ℕ) :
    blockCut p n s (basis p e m) =
      if s.card + m.degree ≤ n then basis p e m else 0 := by
  simp only [blockCut,trunc_basis,limit_mem]

lemma get_cut (n : ℕ) (s : Finset A) (x : Total p A J) :
    get s (truncProj (cutoff A J n) x) = blockCut p n s (get s x) := by
  have h : (get s).comp (truncProj (cutoff A J n)) =
      (blockCut p n s).comp (get s) := by
    apply ext_basis
    rintro ⟨t,e⟩ m
    simp only [ContinuousLinearMap.comp_apply,trunc_basis,cutoff,limit_mem]
    rw [← put_basis]
    by_cases ht : s = t
    · subst t
      by_cases hm : s.card + m.degree ≤ n <;> simp [get_put,cut_basis,hm]
    split <;> simp only [get_put_ne ht,map_zero]
  exact DFunLike.congr_fun h x

lemma edge_cut (n : ℕ) {s : Finset A} {i : A} (hi : i ∉ s) (x : Shell.Space p A J) :
    Shell.insertOp p i (blockCut p n (insert i s) x) =
      blockCut p n s (Shell.insertOp p i x) := by
  have h : (Shell.insertOp p i).comp (blockCut p n (insert i s)) =
      (blockCut p n s).comp (Shell.insertOp p (J := J) i) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,cut_basis,
      card_insert_of_notMem hi,Shell.insert_basis,map_sum]
    have hh (j : J) :
        s.card + (m + Finsupp.single j 1).degree ≤ n ↔ s.card + 1 + m.degree ≤ n := by
      rw [map_add,Finsupp.degree_single]
      omega
    simp only [cut_basis,hh]
    split <;> simp [Shell.insert_basis]
  exact DFunLike.congr_fun h x

theorem boundary_cut (n : ℕ) (x : Total p A J) :
    boundary p A _ (truncProj (cutoff A J n) x) = truncProj (cutoff A J n) (boundary p A _ x) := by
  apply ext
  intro s
  rw [get_cut,get_boundary,get_boundary,map_sum]
  apply sum_congr rfl
  intro i _
  split
  · rw [map_zero]
  · rename_i hi
    rw [get_cut,map_smul,edge_cut n hi]

lemma project_cut (n : ℕ) (s : Finset A) (c : J) (x : Shell.Space p A J) :
    Shell.P p A c (blockCut p n s x) = blockCut p n s (Shell.P p A c x) := by
  have h : (Shell.P p A c).comp (blockCut p n s) = (blockCut p n s).comp (Shell.P p A c) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,cut_basis]
    apply WeightedC0.ext
    rintro ⟨f,u⟩
    rw [blockCut,truncProj_apply]
    by_cases hd : u.degree = m.degree
    · by_cases hm : s.card + m.degree ≤ n
      · rw [ite_eq_left hm,ite_eq_left (by rw [limit_mem,hd]; exact hm)]
      · rw [ite_eq_right hm,map_zero,ite_eq_right (by rw [limit_mem,hd]; exact hm)]
        rfl
    split <;> simp [Shell.P_degree c e m f u hd]
  exact DFunLike.congr_fun h x

lemma polynomial_cut (n : ℕ) (s : Finset A) (x : Shell.Space p A J) :
    ∃ y, Shell.evaluate p A J y = blockCut p n s x := by
  let t := limitSet (A → J) J (fun _ => s.card) n
  let z := blockCut p n s x
  let u : Words.Coeff A J ℂ_[p] := Finsupp.onFinset t z (by
    intro i hi
    by_contra hn
    apply hi
    change truncProj t x i = 0
    rw [truncProj_apply,ite_eq_right hn])
  refine ⟨Words.assemble A J ℂ_[p] u,?_⟩
  rw [Shell.evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  apply WeightedC0.ext
  intro i
  exact includeWord_coeff u i

end GpFruit.Rank.Facial
end
end
end

/- RankZero -/
section
open Finset GammaDwork GpFruit.Silent.Tate
open GpFruit.Rank.Tate (Ball Travel wordWeight)
open GpFruit.Fiber.Koszul (Cube)
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Tensor

variable {p : ℕ} [Fact p.Prime] {A B : Type} [Fintype B]
  {τ : Equiv.Perm (Option B)} {q : ℂ_[p]} {a : Option B → ℂ_[p]} {ρ : ℝ}

/- The even and odd parts of an actual zero-layer lift. The relation
row carries one extra unit of output degree. -/
structure Pair (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B]
    (τ : Equiv.Perm (Option B)) (q : ℂ_[p]) (a : Option B → ℂ_[p]) (ρ : ℝ) where
  even : Operator p (Option B) (Option B)
  rel : Operator p Unit (Option B)
  even_var : Semilinear even τ q a
  rel_var : Semilinear rel τ q a
  even_cost : Travel ρ Line.colDegree even
  rel_cost : Travel ρ Line.relDegree rel
  square : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (rel x) =
    even (Tate.extend (Line.diagonal B (padicValSubring p)) x)

def ofLift {b c : B → padicValSubring p} {hb : Line.Nodes b} {hc : Line.Nodes c}
    {h : 1 ≤ Fintype.card B}
    {F : Ball p (Line.Index B) →L[ℂ_[p]] Ball p (Line.Index B)}
    (M : Lift.Lifting (Lift.zeroLayer b hb h) (Lift.zeroLayer c hc h) τ q a ρ F) :
    Pair p B τ q a ρ :=
  ⟨M.base,M.upper,M.base_var,M.upper_var,M.base_cost,M.upper_cost,M.chain⟩

variable [LinearOrder A] [Fintype A] (σ : Equiv.Perm A) (S : A → Pair p B τ q a ρ)

def rows (s : Finset A) : EndRows p A B :=
  fun i => if i ∈ s then odd none (S i).rel else (S i).even

lemma rows_var (s : Finset A) (i : A) : Semilinear (rows S s i) τ q a := by
  by_cases h : i ∈ s
  · rw [rows,ite_eq_left h]
    exact odd_semilinear _ (S i).rel_var
  rw [rows,ite_eq_right h]
  exact (S i).even_var

lemma rows_edge (s : Finset A) (i : A) (hi : i ∉ s)
    (x : Coeffs p (Option B) (Option B)) :
    oneEdge p B (rows S (insert i s) i x) = rows S s i (oneEdge p B x) := by
  rw [rows,rows,ite_eq_left (mem_insert_self _ _),ite_eq_right hi]
  exact single_chain _ (S i).square x

lemma rows_other (s : Finset A) (i j : A) (hj : j ≠ i) :
    rows S s j = rows S (insert i s) j := by
  simp [rows,hj]

def offset (s : Finset A) (i : A) (_ : Option B) : ℕ :=
  if σ.symm i ∈ s then 1 else 0

lemma offset_sum (s : Finset A) (e : A → Option B) :
    Multi.totalShift (offset σ s) e = s.card := by
  unfold Multi.totalShift offset
  rw [← Equiv.sum_comp σ]
  simp

lemma rows_cost (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (s : Finset A) (i : A) :
    Travel ρ (wordWeight (offset σ s (σ i))) (rows S s i) := by
  by_cases h : i ∈ s
  · have hh : Line.relDegree (B := B) =
        wordWeight (fun _ : Unit => 1) := by
      funext z
      exact Nat.add_comm _ _
    have hc := (S i).rel_cost
    rw [hh] at hc
    have he : offset (B := B) σ s (σ i) = fun _ => 1 := by
      funext j
      simp [offset,h]
    rw [he,rows,ite_eq_left h]
    exact odd_bound (none : Option B) hr hu hc
  · have hh : Line.colDegree (B := B) =
        wordWeight (fun _ : Option B => 0) := by
      funext z
      exact (zero_add _).symm
    have hc := (S i).even_cost
    rw [hh] at hc
    have he : offset (B := B) σ s (σ i) = fun _ => 0 := by
      funext j
      simp [offset,h]
    rw [he,rows,ite_eq_right h]
    exact hc

variable (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)

def separate (s : Finset A) := independent σ τ hq ha (rows S s)
def together (s : Finset A) := common σ τ hq ha (rows S s)

theorem cost (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (hp : ‖q‖ ≤ ρ) (s : Finset A) :
    Travel ρ (height s) (separate σ S hq ha s) ∧
    Travel ρ (height s) (together σ S hq ha s) := by
  have h := Multi.both_cost (B := fun _ => Option B) σ τ hr hu hp ha (offset σ s)
    (rows S s) (rows_cost σ S hr hu s)
  have hw (K : Type) :
      (wordWeight (J := K) (Multi.totalShift (offset (B := B) σ s))) = height s := by
    funext z
    rw [wordWeight,offset_sum,height,Nat.add_comm]
  rw [← hw (A × Option B),← hw (Option B)]
  exact h

abbrev Plane (p : ℕ) [Fact p.Prime] (A B K : Type) :=
  Cube A (Coeffs p (A → Option B) K)

theorem separate_chain (x : Plane p A B (A × Option B)) :
    diff (complete p Prod.mk)
        (permute σ (fun s => (separate σ S hq ha s).toLinearMap) x) =
      permute σ (fun s => (separate σ S hq ha s).toLinearMap)
        (diff (complete p Prod.mk) x) := by
  apply chain
  intro s i hi y
  exact DFunLike.congr_fun (independent_chain σ τ hq ha _ _
    i (rows_var S (insert i s)) (rows_var S s) (rows_edge S s i hi) (rows_other S s i)) y

theorem together_chain (x : Plane p A B (Option B)) :
    diff (complete p (fun _ : A => id))
        (permute σ (fun s => (together σ S hq ha s).toLinearMap) x) =
      permute σ (fun s => (together σ S hq ha s).toLinearMap)
        (diff (complete p (fun _ : A => id)) x) := by
  apply chain
  intro s i hi y
  exact DFunLike.congr_fun (common_chain σ τ hq ha _ _
    i (rows_var S (insert i s)) (rows_var S s) (rows_edge S s i hi) (rows_other S s i)) y

variable [DecidableEq B]

def ratio (τ : Equiv.Perm (Option B)) (q : ℂ_[p]) :=
  (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
    (1 - q • τ.permMatrix ℂ_[p]).det

theorem layer_trace (hp : ‖q‖ < 1) (s : Finset A) :
    IsNuclear (separate σ S hp.le ha s) ∧ IsNuclear (together σ S hp.le ha s) ∧
      nuclearTrace (together σ S hp.le ha s) =
        ratio σ τ q * nuclearTrace (separate σ S hp.le ha s) := by
  have ht := product_trace (B := fun _ => Option B) σ τ
    (fun i e => rows S s i (basis p e 0)) hp ha
  exact ⟨ht.1,ht.2.1,ht.2.2.2.2⟩

/- Only a returned set of odd rows contributes a diagonal block.
The homological sign and the sign of reordering the odd rows both
enter the trace. -/
def signed {K : Type} (T : Finset A → Operator p (A → Option B) K) : ℂ_[p] :=
  ∑ s : Finset A, if s.image σ = s then
    (-1 : ℂ_[p]) ^ s.card * twist ℂ_[p] σ s * nuclearTrace (T s) else 0

lemma stable_image (s : Finset A) :
    s.image σ = s ↔ ∀ i, σ i ∈ s ↔ i ∈ s := by
  constructor
  · intro h i
    calc
      σ i ∈ s ↔ σ i ∈ s.image σ := by rw [h]
      _ ↔ _ := by simp
  · intro h
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [h]
    simp

theorem signed_fixed {K : Type} (T : Finset A → Operator p (A → Option B) K) :
    signed σ T = ∑ s : Stable σ, (-1 : ℂ_[p]) ^ s.val.card * koszul σ s ℂ_[p] *
      nuclearTrace (T s.val) := by
  rw [signed,← sum_filter]
  rw [Finset.sum_subtype (p := fun s : Finset A => ∀ i, σ i ∈ s ↔ i ∈ s)
    _ (fun s => by rw [mem_filter, and_iff_right (mem_univ _),stable_image])]
  apply sum_congr rfl
  intro s _
  rw [koszul_twist]

lemma rows_const (M : Pair p B τ q a ρ) (s : Finset A) :
    rows (fun _ => M) s = onRows M.even ((relation none).pad M.rel) s := by
  funext i
  by_cases hi : i ∈ s <;> simp [rows,onRows,odd_pad,hi]

theorem signed_super (M : Pair p B τ q a ρ) :
    signed σ (together σ (fun _ => M) hq ha) =
      superTrace σ τ hq ha M.even ((relation none).pad M.rel) := by
  rw [signed_fixed,superTrace]
  simp only [together,rows_const]

theorem signed_trace (hp : ‖q‖ < 1) :
    signed σ (together σ S hp.le ha) = ratio σ τ q * signed σ (separate σ S hp.le ha) := by
  rw [signed,signed,mul_sum]
  apply sum_congr rfl
  intro s _
  split
  · rw [(layer_trace σ S ha hp s).2.2]
    ring
  · rw [mul_zero]

theorem character {G : Type} [Fintype G] (hp : ‖q‖ < 1)
    (act : G → Equiv.Perm A) (w : G → ℂ_[p]) :
    (∑ g, w g * signed (act g) (together (act g) S hp.le ha)) =
      ∑ g, w g * ratio (act g) τ q * signed (act g) (separate (act g) S hp.le ha) := by
  apply sum_congr rfl
  intro g _
  rw [signed_trace (act g) S ha hp, mul_assoc]

abbrev GroupRows (d k : ℕ) := Equiv.Perm (Fin d) × Equiv.Perm (Fin k)

def onRows {d k : ℕ} (e : A ≃ (Fin d ⊕ Fin k)) (g : GroupRows d k) : Equiv.Perm A :=
  (e.trans (Equiv.sumCongr g.1 g.2)).trans e.symm

def chi (p : ℕ) [Fact p.Prime] {d k : ℕ} (g : GroupRows d k) : ℂ_[p] :=
  ((Equiv.Perm.sign g.1 : ℤ) : ℂ_[p]) / Fintype.card (GroupRows d k)

theorem two_blocks {d k : ℕ} (e : A ≃ (Fin d ⊕ Fin k)) (hp : ‖q‖ < 1) :
    (∑ g : GroupRows d k, chi p g * signed (onRows e g) (together (onRows e g) S hp.le ha)) =
      ∑ g : GroupRows d k, chi p g * ratio (onRows e g) τ q *
        signed (onRows e g) (separate (onRows e g) S hp.le ha) :=
  character S ha hp (onRows e) (chi p)

end GpFruit.Rank.Tensor
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPCharacters
section
-- Adapted from DswStepPerturbedSawinSum/Characters by @xiao-qiu-qiu 10423e4295.

/- SilentProjection -/
section
noncomputable section
namespace GpFruit.Silent.Tate

open GammaDwork Finset Equiv
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E J G : Type}
variable [Fintype A] [LinearOrder A] [Fintype E] [Fintype J]
variable {σ ρ : Perm A} {τ π : Perm J} {q r : ℂ_[p]} {a b : J → ℂ_[p]}
variable {U V X Y : Operator p E J}

abbrev CubeOp (p : ℕ) [Fact p.Prime] (A E J : Type) :=
  Operator p (Finset A × (A → E)) J

def action (σ : Perm A) : CubeOp p A E J :=
  signed σ (fun _ => reorder σ)

omit [Fintype E] [Fintype J] in
theorem action_mul (ρ σ : Perm A) :
    (action ρ : CubeOp p A E J).comp (action σ) = action (ρ * σ) := by
  unfold action
  rw [signed_comp]
  simp only [reorder_comp]

omit [Fintype E] [Fintype J] in
theorem action_one : (action 1 : CubeOp p A E J) = 1 := by
  apply ext_put
  intro s x
  rw [action,signed_one]
  have h : (reorder 1 : Operator p (A → E) J) = 1 := by
    apply ext_basis
    intro e m
    rw [reorder_basis]
    rfl
  rw [h]
  rfl

omit [Fintype A] [LinearOrder A] [Fintype E] [Fintype J] in
theorem onRows_var (hU : Semilinear U τ q a) (hV : Semilinear V τ q a)
    (s : Finset A) (i : A) : Semilinear (onRows U V s i) τ q a := by
  unfold onRows
  split <;> assumption

theorem action_assembled (ρ σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (action ρ).comp (assembled σ τ hq ha U V) = assembled (ρ * σ) τ hq ha U V := by
  unfold action assembled
  rw [signed_comp]
  exact congrArg (signed (ρ * σ)) (funext fun s =>
    reorder_common ρ σ hq ha (onRows_var hU hV s))

theorem assembled_action (ρ σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (assembled ρ τ hq ha U V).comp (action σ) = assembled (ρ * σ) τ hq ha U V := by
  unfold action assembled
  rw [signed_comp]
  apply congrArg (signed (ρ * σ))
  funext s
  rw [common_reorder ρ σ hq ha (onRows_var hU hV (Digits.send σ s))]
  have he : (fun i => onRows U V (Digits.send σ s) (σ i)) = onRows U V s := by
    funext i
    by_cases hi : i ∈ s <;> simp [onRows,Digits.mem_send,hi]
  rw [he]

theorem assembled_comp (ρ σ : Perm A) (hr : ‖r‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hX : Semilinear X π r b) (hY : Semilinear Y π r b)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (assembled ρ π hr hb X Y).comp (assembled σ τ hq ha U V) =
      assembled (ρ * σ) (π * τ) (scalar_bound hr hq) (offset_bound τ hq ha hb)
        (X.comp U) (Y.comp V) := by
  unfold assembled
  rw [signed_comp]
  apply congrArg (signed (ρ * σ))
  funext s
  rw [common_comp ρ σ hr hb (onRows_var hX hY (Digits.send σ s)) hq ha (onRows_var hU hV s)]
  apply congrArg (common _ _ _ _)
  funext i
  simp only [onRows,Digits.mem_send]
  split <;> rfl

theorem assembled_pow (σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) (n : ℕ) :
    (assembled σ τ hq ha U V) ^ n =
      assembled (σ ^ n) (τ ^ n) (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n)
        (U ^ n) (V ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero,iterateOffset]
    apply ext_put
    intro s x
    have h : onRows (1 : Operator p E J) 1 s = (fun _ => 1) := by
      funext i
      simp [onRows]
    rw [assembled,signed_one,h,common_one]
    rfl
  | succ n ih =>
    rw [pow_succ',ih]
    change (assembled σ τ hq ha U V).comp (assembled (σ ^ n) (τ ^ n)
      (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n) (U ^ n) (V ^ n)) = _
    rw [assembled_comp _ _ _ _ hU hV _ _ (hU.pow n) (hV.pow n)]
    simp only [pow_succ',iterateOffset]
    rfl

variable [Group G] [Fintype G]

def characterAction (g : G →* Perm A) (χ : G →* ℂ_[p]) (i : G) :
    CubeOp p A E J := χ i • action (g i)

def projector (g : G →* Perm A) (χ : G →* ℂ_[p]) : CubeOp p A E J :=
  Nuclear.average (characterAction g χ)

omit [Fintype E] [Fintype J] in
theorem projector_sq (g : G →* Perm A) (χ : G →* ℂ_[p]) :
    (projector g χ : CubeOp p A E J).comp (projector g χ) = projector g χ := by
  apply ContinuousLinearMap.ext
  intro x
  refine Nuclear.average_projector (g := characterAction (J := J) (E := E) g χ) ?_ x
  intro i j y
  simp only [characterAction,smul_apply,map_smul,smul_smul,map_mul]
  rw [← ContinuousLinearMap.comp_apply,action_mul,mul_comm (χ j)]

theorem projector_assembled (g : G →* Perm A) (χ : G →* ℂ_[p])
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (projector g χ).comp (assembled 1 τ hq ha U V) =
      (assembled 1 τ hq ha U V).comp (projector g χ) := by
  apply ContinuousLinearMap.ext
  intro x
  refine Nuclear.average_commute (characterAction (E := E) (J := J) g χ)
    (characterAction g χ) (assembled (1 : Perm A) τ hq ha U V).toLinearMap ?_ x
  intro i y
  have h : (action (g i)).comp (assembled 1 τ hq ha U V) =
      (assembled 1 τ hq ha U V).comp (action (g i)) := by
    rw [action_assembled _ _ _ _ hU hV,assembled_action _ _ _ _ hU hV,mul_one,one_mul]
  change χ i • action (g i) (assembled 1 τ hq ha U V y) =
    assembled 1 τ hq ha U V (χ i • action (g i) y)
  rw [map_smul]
  exact congrArg (χ i • ·) (DFunLike.congr_fun h y)

omit [Fintype E] [Fintype J] in
theorem projected_trace (g : G →* Perm A) (χ : G →* ℂ_[p]) {T : CubeOp p A E J}
    (ht : IsNuclear T) :
    nuclearTrace ((projector g χ).comp T) =
      (∑ i, χ i * nuclearTrace ((action (g i)).comp T)) / (Fintype.card G : ℂ_[p]) := by
  have ht' (i : G) := ht.comp_left (characterAction (E := E) (J := J) g χ i)
  have h : (projector g χ).comp T =
      (Fintype.card G : ℂ_[p])⁻¹ • ∑ i, (characterAction g χ i).comp T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [projector,ContinuousLinearMap.comp_apply,Nuclear.average_apply,
      smul_apply,sum_apply]
  rw [h,nuclearTrace_smul,Nuclear.trace_sum _ _ ht',div_eq_mul_inv,mul_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he : (characterAction g χ i).comp T = χ i • (action (g i)).comp T := rfl
  rw [he,nuclearTrace_smul]

abbrev Marks (d k : ℕ) := Perm (Fin d) × Perm (Fin k)

def markedAction {d k : ℕ} (e : A ≃ (Fin d ⊕ Fin k)) : Marks d k →* Perm A where
  toFun g := (e.trans (Equiv.sumCongr g.1 g.2)).trans e.symm
  map_one' := by
    ext i
    change e.symm (Equiv.sumCongr (1 : Perm (Fin d)) (1 : Perm (Fin k)) (e i)) = i
    have ho : Equiv.sumCongr (1 : Perm (Fin d)) (1 : Perm (Fin k)) (e i) = e i := by
      cases e i <;> rfl
    rw [ho,e.symm_apply_apply]
  map_mul' g h := by
    ext i
    change e.symm (Equiv.sumCongr (g.1 * h.1) (g.2 * h.2) (e i)) =
      e.symm (Equiv.sumCongr g.1 g.2 (e (e.symm (Equiv.sumCongr h.1 h.2 (e i)))))
    rw [e.apply_symm_apply]
    cases e i <;> rfl

def markSign (p d k : ℕ) [Fact p.Prime] : Marks d k →* ℂ_[p] where
  toFun g := ((Perm.sign g.1 : ℤ) : ℂ_[p])
  map_one' := by simp
  map_mul' := by intro g h; simp [Units.val_mul]

theorem action_trace (ρ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    nuclearTrace ((action ρ).comp ((assembled 1 τ hq ha U V).comp degreeSign)) =
      nuclearTrace ((assembled ρ τ hq ha U V).comp degreeSign) := by
  rw [← ContinuousLinearMap.comp_assoc,action_assembled _ _ hq ha hU hV,mul_one]

variable [DecidableEq J]

set_option maxHeartbeats 600000 in
theorem zero_projected (g : G →* Perm A) (χ : G →* ℂ_[p])
    {b : ℕ} [NeZero b] {D : Operator p Unit J}
    (c : E) (hU : Semilinear U τ ((p^b : ℕ) : ℂ_[p]) a)
    (hD : Semilinear D τ ((p^b : ℕ) : ℂ_[p]) a)
    (nu : ‖U‖ ≤ 1) (nd : ‖D‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    (∑ i, χ i * (GpFruit.Grid.ratio (g i) τ p b * ∏ z : Cycles (g i),
      (nuclearTrace (U ^ Fintype.card (Rows (g i) z)) -
       nuclearTrace (D ^ Fintype.card (Rows (g i) z))))) / (Fintype.card G : ℂ_[p]) =
    nuclearTrace ((projector g χ).comp ((assembled 1 τ (power_contract p b).le ha U
      ((relation c).pad D)).comp degreeSign)) := by
  have hn := assembled_nuclear (1 : Perm A) τ (power_contract p b) ha U ((relation c).pad D)
  refine Eq.trans ?_ (projected_trace g χ (hn.comp_right degreeSign)).symm
  refine congrArg (fun z : ℂ_[p] => z / (Fintype.card G : ℂ_[p])) ?_
  refine sum_congr rfl fun i _ => congrArg (fun z => χ i * z) ?_
  exact (assembled_ratio (g i) τ c hU hD nu nd ha).trans
    (action_trace (g i) (power_contract p b).le ha hU ((relation c).pad_semilinear hD)).symm

end GpFruit.Silent.Tate
end
end

/- SilentTransfer -/
section
noncomputable section
namespace GpFruit.Silent.Tate

open GammaDwork Finset Filter GammaProg.RH GammaProg.RH.Toric
open scoped Classical BigOperators Topology

section Algebra
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

theorem inner_inverse (d : Module.End K X) :
    ∃ r : Module.End K X, ∀ x, d (r (d x)) = d x := by
  obtain ⟨s,hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨t,ht⟩ := d.range.subtype.exists_leftInverse_of_injective d.range.ker_subtype
  refine ⟨s.comp t,fun x => ?_⟩
  have he : t (d x) = d.rangeRestrict x := LinearMap.congr_fun ht (d.rangeRestrict x)
  rw [LinearMap.comp_apply,he]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))

/- Algebraic exactness suffices after cutting the source to finitely many heights. -/
theorem null_homotopy (d Z : Module.End K X) (hd : ∀ x, d (d x) = 0)
    (hz : ∀ x, d (Z x) = Z (d x))
    (hb : ∀ x, d x = 0 → ∃ y, d y = Z x) :
    ∃ H : Module.End K X, ∀ x, Z x = d (H x) + H (d x) := by
  obtain ⟨r,hr⟩ := inner_inverse d
  let P := LinearMap.id (R := K) (M := X) - r.comp d - d.comp r
  have hp (x) : P x = x - r (d x) - d (r x) := rfl
  have h1 (x) : d (P x) = 0 := by rw [hp,map_sub,map_sub,hr,hd,sub_self,sub_zero]
  have h2 (x) : P (d x) = 0 := by rw [hp,hd,map_zero,sub_zero,hr,sub_self]
  refine ⟨Z.comp r + r.comp (Z.comp P),fun x => ?_⟩
  obtain ⟨y,hy⟩ := hb _ (h1 x)
  change Z x = d (Z (r x) + r (Z (P x))) + (Z (r (d x)) + r (Z (P (d x))))
  rw [h2,map_zero,map_zero,add_zero,map_add,hz,← hy,hr,hy,hp,map_sub,map_sub]
  abel

end Algebra

variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {u : J → PosReal}

abbrev EndSpace (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) :=
  WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w

def cutoffMap (H : Module.End ℂ_[p] (WeightedC0 p I w)) (s : Finset I) : EndSpace p w :=
  ∑ i ∈ s, (WeightedC0.coordCLM i).smulRight (H (Toric.pt w i))

theorem cutoffMap_apply (H : Module.End ℂ_[p] (WeightedC0 p I w)) (s : Finset I)
    (x : WeightedC0 p I w) : cutoffMap H s x = H (truncProj s x) := by
  have he : truncProj s x = ∑ i ∈ s, x i • Toric.pt w i := by
    apply WeightedC0.ext
    intro i
    rw [truncProj_apply,WeightedC0.sum_apply]
    by_cases hi : i ∈ s
    · rw [sum_eq_single_of_mem i hi]
      · simp [hi,WeightedC0.smul_apply,pt_apply]
      · intro k _ hk
        simp [WeightedC0.smul_apply,pt_apply,hk.symm]
    rw [ite_eq_right hi]
    symm
    exact sum_eq_zero fun k hk => by
      have hne : i ≠ k := fun he => hi (he.symm ▸ hk)
      simp [WeightedC0.smul_apply,pt_apply,hne]
  rw [he,map_sum,cutoffMap,sum_apply]
  refine sum_congr rfl fun i _ => ?_
  exact (map_smul H _ _).symm

theorem trace_cutoff {V : EndSpace p w} (hv : IsNuclear V)
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => nuclearTrace (V.comp (truncProj (s n)))) atTop (𝓝 (nuclearTrace V)) := by
  have he (n : ℕ) : nuclearTrace (V.comp (truncProj (s n))) =
      ∑ i ∈ s n, matrixEntry V i i := by
    rw [nuclearTrace_comp_comm hv,nuclearTrace_truncProj_comp,Matrix.trace]
    exact Finset.sum_coe_sort (s n) (fun i => matrixEntry V i i)
  simp_rw [he]
  exact hv.summable_diag.hasSum.comp hs

theorem trace_anticommute {D Z V : EndSpace p w} (hv : IsNuclear V)
    (hd : ∀ x, D (D x) = 0) (hz : ∀ x, D (Z x) = Z (D x))
    (hc : ∀ x, V (D x) = -D (V x))
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop)
    (hcut : ∀ n x, D (truncProj (s n) x) = truncProj (s n) (D x))
    (hb : ∀ n x, D x = 0 → ∃ y, D y = Z (truncProj (s n) x)) :
    nuclearTrace (V.comp Z) = 0 := by
  have he (n : ℕ) : nuclearTrace ((V.comp Z).comp (truncProj (s n))) = 0 := by
    let R := Z.comp (truncProj (s n))
    have hr (x) : D (R x) = R (D x) := by
      simp only [R,ContinuousLinearMap.comp_apply,hz,hcut]
    obtain ⟨H,hH⟩ := null_homotopy D.toLinearMap R.toLinearMap hd hr (hb n)
    let B := cutoffMap H (s n)
    have eq : (V.comp Z).comp (truncProj (s n)) =
        (V.comp B).comp D - D.comp (V.comp B) := by
      apply ContinuousLinearMap.ext
      intro x
      change V (Z (truncProj (s n) x)) = V (B (D x)) - D (V (B x))
      have h : Z (truncProj (s n) x) = D (B x) + B (D x) := by
        simp only [B,cutoffMap_apply]
        rw [← hcut n]
        have hi : truncProj (s n) (truncProj (s n) x) = truncProj (s n) x := by
          apply WeightedC0.ext
          intro i
          simp only [truncProj_apply]
          split <;> rfl
        have h := hH (truncProj (s n) x)
        change Z (truncProj (s n) (truncProj (s n) x)) = _ at h
        rw [hi] at h
        exact h
      rw [h,map_add,hc,sub_eq_add_neg,add_comm]
    have hn := hv.comp_right B
    rw [eq,nuclearTrace_sub (hn.comp_right D) (hn.comp_left D),
      nuclearTrace_comp_comm hn,sub_self]
  have ht := trace_cutoff (hv.comp_right Z) hs
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/- Projected cycles mapping to zero in the saturated target are boundaries.
   The chosen section of the target need not commute with the branch. -/
theorem saturated_trace {D P T G : EndSpace p w} (hT : IsNuclear T)
    (A : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J u)
    (L : WeightedC0 p J u →L[ℂ_[p]] WeightedC0 p I w)
    (Q : EndSpace p u) (hd : ∀ x, D (D x) = 0)
    (hp : ∀ x, D (P x) = P (D x)) (ht : ∀ x, T (D x) = D (T x))
    (hg : ∀ x, G (D x) = -D (G x)) (hgp : ∀ x, G (P x) = P (G x))
    (hA : ∀ x, A (D x) = 0) (hL : ∀ y, D (L y) = 0)
    (hGL : ∀ y, G (L y) = L y)
    (hQ : ∀ x, A (P x) = Q (A x)) (htp : ∀ x, T (P x) = P (T x))
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop)
    (hcut : ∀ n x, D (truncProj (s n) x) = truncProj (s n) (D x))
    (hex : ∀ n x, D x = 0 → ∃ y, D y = P (truncProj (s n) x - L (A (truncProj (s n) x)))) :
    nuclearTrace (P.comp (T.comp G)) = nuclearTrace (Q.comp (A.comp (T.comp L))) := by
  let Z := P - (P.comp L).comp A
  have hz (x) : Z x = P x - P (L (A x)) := rfl
  have hdZ (x) : D (Z x) = Z (D x) := by
    simp only [hz,map_sub,hp,hL,hA,map_zero]
  have hb (n x) (hx : D x = 0) : ∃ y, D y = Z (truncProj (s n) x) := by
    rw [hz,← map_sub]
    exact hex n x hx
  have hc (x) : (T.comp G) (D x) = -D ((T.comp G) x) := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hg,map_neg,ht]
  have hn := hT.comp_right G
  have he := trace_anticommute hn hd hdZ hc hs hcut hb
  have heq : (T.comp G).comp Z =
      (T.comp G).comp P - ((T.comp G).comp (P.comp L)).comp A := by
    apply ContinuousLinearMap.ext
    intro x
    change (T.comp G) (Z x) = (T.comp G) (P x) - (T.comp G) (P (L (A x)))
    rw [hz,map_sub]
  rw [heq,nuclearTrace_sub (hn.comp_right P) ((hn.comp_right (P.comp L)).comp_right A),
    nuclearTrace_comp_comm hn P,nuclearTrace_comp_comm (hn.comp_right (P.comp L)) A,
    sub_eq_zero] at he
  rw [he]
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  change A (T (G (P (L y)))) = Q (A (T (L y)))
  rw [hgp,hGL,htp,hQ]

end GpFruit.Silent.Tate
end
end

/- RankSaturation -/
section
section
open Finset GammaDwork MvPolynomial GpFruit.Fiber GpFruit.Silent.Tate GpFruit.Thin.Ordered
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J B : Type} [LinearOrder A] [Fintype A]
  [Fintype J] [Fintype B] {d k : ℕ}

abbrev FiniteChains (p : ℕ) [Fact p.Prime] (A J : Type) :=
  Ordered.Chains A J (MvPolynomial J ℂ_[p])

def embed (p : ℕ) [Fact p.Prime] (A J : Type) [Fintype A] :
    FiniteChains p A J →ₗ[ℂ_[p]] Total p A J where
  toFun x := ∑ s, put s (Shell.evaluate p A J (x s))
  map_add' x y := by simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

lemma face_embed (s : Finset A) (x : FiniteChains p A J) :
    get s (embed p A J x) = Shell.evaluate p A J (x s) := by
  change get s (∑ t, put t (Shell.evaluate p A J (x t))) = _
  rw [map_sum,sum_eq_single s]
  · rw [get_put]
  · intro t _ ht
    exact get_put_ne ht.symm _
  · simp

lemma embed_inj : Function.Injective (embed p A J) := by
  intro x y h
  funext s
  apply evaluate_inj p A J
  rw [← face_embed,← face_embed,h]

lemma eval_atoms {L M : Shell.Poly p A J →ₗ[ℂ_[p]] Shell.Space p A J}
    (h : ∀ e m, L (Shell.atom p e m) = M (Shell.atom p e m)) (x : Shell.Poly p A J) :
    L x = M x := by
  obtain ⟨u,rfl⟩ := (Words.assemble A J ℂ_[p]).surjective x
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single z a =>
    obtain ⟨e,m⟩ := z
    have he : Finsupp.single (e,m) a = a • Tate.unitVec ℂ_[p] (e,m) := by
      rw [Tate.unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,Words.assemble_unit,← Shell.atom,map_smul,map_smul,h]

set_option maxHeartbeats 650000 in
lemma eval_edge (i : A) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (Ordered.edge X i x) = Shell.insertOp p i (Shell.evaluate p A J x) := by
  let L : Module.End ℂ_[p] (Shell.Poly p A J) :=
    (Ordered.edge (X : J → MvPolynomial J ℂ_[p]) i).restrictScalars ℂ_[p]
  refine eval_atoms (p := p) (A := A) (J := J)
    (L := (Shell.evaluate p A J).comp L)
    (M := (Shell.insertOp p (J := J) i).toLinearMap.comp (Shell.evaluate p A J)) ?_ x
  intro e m
  change Shell.evaluate p A J (Ordered.edge X i (Shell.atom p e m)) =
    Shell.insertOp p i (Shell.evaluate p A J (Shell.atom p e m))
  rw [Shell.evaluate_atom,Shell.insert_basis,Shell.atom,map_smul,Ordered.edge_word,
    Shell.atom_insert,map_sum]
  simp only [Shell.evaluate_atom]

lemma eval_C (a : ℂ_[p]) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (C (σ := J) a • x) = a • Shell.evaluate p A J x := by
  rw [show C (σ := J) a = algebraMap ℂ_[p] (MvPolynomial J ℂ_[p]) a from rfl,
    IsScalarTower.algebraMap_smul,map_smul]

theorem embed_boundary (x : FiniteChains p A J) :
    boundary p A J (embed p A J x) = embed p A J (Ordered.D X x) := by
  apply ext
  intro s
  rw [get_boundary,face_embed,Ordered.D,Tensor.component,map_sum]
  apply sum_congr rfl
  intro i _
  split
  · rw [map_zero]
  · have hs : parity (MvPolynomial J ℂ_[p]) i s = C (parity ℂ_[p] i s) := by
      simp only [Fiber.Koszul.parity,map_pow,map_neg,map_one]
    rw [hs,eval_C,eval_edge,face_embed]

def mask (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] [LinearOrder A] (c : J) :
    CubeOp p A J J :=
  Silent.Tate.signed 1 (fun s => Tensor.relabel p J (Ordered.fill c s))

lemma get_mask (s : Finset A) (c : J) (x : Total p A J) :
    get s (mask p A c x) = Tensor.relabel p J (Ordered.fill c s) (get s x) := by
  have h := get_signed (1 : Equiv.Perm A)
    (fun t => Tensor.relabel p J (Ordered.fill c t)) s x
  rw [← Tensor.send_image,Digits.send_one,Digits.twist_one,one_smul] at h
  exact h

lemma eval_turn (σ : Equiv.Perm A) (c : J) (s : Finset A) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s) x) =
      reorder σ (Tensor.relabel p J (Ordered.fill c s) (Shell.evaluate p A J x)) := by
  refine eval_atoms
    (L := (Shell.evaluate p A J).comp
      ((Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s)).restrictScalars ℂ_[p]))
    (M := ((reorder σ).comp (Tensor.relabel p J (Ordered.fill c s))).toLinearMap.comp
      (Shell.evaluate p A J)) ?_ x
  intro e m
  change Shell.evaluate p A J (Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s) (Shell.atom p e m)) =
    reorder σ (Tensor.relabel p J (Ordered.fill c s) (Shell.evaluate p A J (Shell.atom p e m)))
  rw [Shell.evaluate_atom,Tensor.relabel_basis,reorder_basis,Shell.atom,map_smul,
    Ordered.map_word,← Shell.atom,Shell.evaluate_atom]
  rfl

lemma embed_action (σ : Equiv.Perm A) (c : J) (x : FiniteChains p A J) :
    Silent.Tate.action σ (mask p A c (embed p A J x)) = embed p A J (Ordered.spin _ σ c x) := by
  apply ext
  intro t
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image σ = t :=
    ⟨t.image σ.symm,by simp [image_image,Function.comp_def]⟩
  have hs : twist (MvPolynomial J ℂ_[p]) σ s = C (twist ℂ_[p] σ s) := by
    simp only [twist,map_prod,apply_ite C,map_neg,map_one]
  rw [Silent.Tate.action,get_signed,get_mask,face_embed,face_embed,Ordered.spin_at,hs,eval_C,eval_turn]

variable (e : A ≃ Fin d ⊕ Fin k)

def marked (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (c : J) : CubeOp p A J J :=
  (projector (markedAction e) (markSign p d k)).comp (mask p A c)

theorem embed_marked (c : J) (x : FiniteChains p A J) :
    marked p e c (embed p A J x) = embed p A J (Ordered.avg ℂ_[p] e c x) := by
  have h (a : ℂ_[p]) (z : FiniteChains p A J) :
      embed p A J (C (σ := J) a • z) = a • embed p A J z := by
    rw [show C (σ := J) a = algebraMap ℂ_[p] (MvPolynomial J ℂ_[p]) a from rfl,
      IsScalarTower.algebraMap_smul,map_smul]
  rw [marked,ContinuousLinearMap.comp_apply,projector,Nuclear.average_apply,
    Ordered.avg_apply,h,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  have hs : Ordered.sign (MvPolynomial J ℂ_[p]) g = C (markSign p d k g) := by
    change _ = C (σ := J) ((Equiv.Perm.sign g.1 : ℤ) : ℂ_[p])
    rw [map_intCast]
    rfl
  rw [characterAction,ContinuousLinearMap.smul_apply,embed_action,Ordered.act,
    LinearMap.smul_apply,hs,h]
  rfl

end GpFruit.Rank.Facial
end
end

section
open Finset GammaDwork MvPolynomial GpFruit.Fiber GpFruit.Silent.Tate GpFruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J B : Type} [LinearOrder A] [Fintype A]
    [Fintype J] [Fintype B] {d k : ℕ}

def ground (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) : CubeOp p A J J :=
  (put ∅).comp ((Shell.P p A c).comp (get ∅))

lemma ground_apply (c : J) (x : Total p A J) : ground p A c x = put ∅ (Shell.P p A c (get ∅ x)) :=
  rfl

lemma boundary_sub (c : J) (x : Total p A J) :
    boundary p A J (x - ground p A c x) = boundary p A J x := by
  rw [map_sub,ground_apply,boundary_ground,sub_zero]

lemma ground_zero (c : J) (x : Total p A J) : ground p A c (boundary p A J x) = 0 := by
  rw [ground_apply,ground_boundary,map_zero]

lemma clear_zero (c : J) (x : Total p A J) :
    Shell.W p A c (get ∅ (x - ground p A c x)) = 0 := by
  rw [ground_apply,map_sub,get_put,map_sub,Shell.W_P,sub_self]

lemma finite_cut (n : ℕ) (x : Total p A J) :
    ∃ z, embed p A J z = truncProj (cutoff A J n) x := by
  choose z hz using fun s => polynomial_cut n s (get s x)
  refine ⟨z,ext fun s => ?_⟩
  rw [face_embed,get_cut,hz]

lemma cut_put (n : ℕ) (s : Finset A) (x : Shell.Space p A J) :
    truncProj (cutoff A J n) (put s x) = put s (blockCut p n s x) := by
  apply ext
  intro t
  rw [get_cut]
  by_cases ht : t = s
  · subst t
    rw [get_put,get_put]
  rw [get_put_ne ht,get_put_ne ht,map_zero]

lemma finite_sub (n : ℕ) (c : J) (x : Total p A J) :
    ∃ z, embed p A J z = truncProj (cutoff A J n) x -
        ground p A c (truncProj (cutoff A J n) x) := by
  obtain ⟨z,hz⟩ := finite_cut n (x - ground p A c x)
  refine ⟨z,?_⟩
  rw [hz,map_sub,ground_apply,ground_apply,cut_put,get_cut,project_cut]

variable (e : A ≃ Fin d ⊕ Fin k)

lemma atom_face (s : Finset A) (w : A → J) (u : J →₀ ℕ) :
    embed p A J (Pi.single s (Shell.atom p w u)) = basis p (s,w) u := by
  rw [← put_basis]
  apply ext
  intro t
  rw [face_embed]
  by_cases ht : t = s
  · subst t
    rw [Pi.single_eq_same,Shell.evaluate_atom,get_put]
  rw [Pi.single_eq_of_ne ht,map_zero,get_put_ne ht]

/- Equality of the two bounded operators follows from the polynomial
chain identity on all coordinate vectors, with no choice of a norm
for a homotopy on the infinite sum. -/
theorem marked_chain (c : J) (x : Total p A J) :
    boundary p A J (marked p e c x) = marked p e c (boundary p A J x) := by
  have h : (boundary p A J).comp (marked p e c) = (marked p e c).comp (boundary p A J) := by
    apply ext_basis
    rintro ⟨s,w⟩ u
    rw [← atom_face,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      embed_marked,embed_boundary,embed_boundary,embed_marked,Ordered.avg_chain]
  exact DFunLike.congr_fun h x

def remainder (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (c : J) : CubeOp p A J J :=
  (marked p e c).comp (1 - ground p A c)

lemma remainder_apply (c : J) (x : Total p A J) :
    remainder p e c x = marked p e c (x - ground p A c x) := rfl

theorem remainder_chain (c : J) (x : Total p A J) :
    boundary p A J (remainder p e c x) = remainder p e c (boundary p A J x) := by
  rw [remainder_apply,marked_chain,boundary_sub,remainder_apply,ground_zero,sub_zero]

theorem truncated_exact (hd : d < Fintype.card B) (n : ℕ) (x : Total p A (Option B))
    (hx : boundary p A _ x = 0) :
    ∃ y, boundary p A _ y = remainder p e none (truncProj (cutoff A (Option B) n) x) := by
  obtain ⟨z,hz⟩ := finite_sub n none x
  have hD : Ordered.D X z = 0 := by
    apply embed_inj (p := p)
    rw [← embed_boundary,hz,boundary_sub,boundary_cut,hx,map_zero,map_zero]
  have hW : Words.chart A X none (z ∅) = 0 := by
    apply evaluate_inj p A _
    rw [← Shell.W_evaluate,← face_embed,hz,clear_zero,map_zero]
  obtain ⟨y,hy⟩ := Ordered.avg_boundary e hd z hD hW
  refine ⟨embed p A _ y,?_⟩
  rw [embed_boundary,hy,← embed_marked,hz,remainder_apply]

end GpFruit.Rank.Facial
end
end
end

/- RankTrace -/
section
open GammaDwork Finset Equiv GpFruit.Silent.Tate GpFruit.Fiber
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]
  {τ : Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}

/- Every input letter of a padded relation has the same column.
Hence replacing all those letters by a single fixed symbol has
no effect on the branch, even with a nonzero translation. -/
omit [LinearOrder A] in
lemma common_mask (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (c : J) (U : Operator p J J) (V : Operator p Unit J) (s : Finset A) (x : Shell.Space p A J) :
    common σ τ hq ha (onRows U ((relation c).pad V) s)
      (Tensor.relabel p J (Ordered.fill c s) x) =
        common σ τ hq ha (onRows U ((relation c).pad V) s) x := by
  let T := onRows U ((relation c).pad V) s
  let F := common σ τ hq ha T
  have he : F.comp (Tensor.relabel p J (Ordered.fill c s)) = F := by
    have hf : Semilinear F τ q a := common_var _ _ _ _ _
    refine semilinear_ext ?_ hf ?_
    · intro j y
      rw [ContinuousLinearMap.comp_apply,Tensor.relabel_var,hf j,ContinuousLinearMap.comp_apply]
    intro w
    rw [ContinuousLinearMap.comp_apply,Tensor.relabel_basis]
    have h (i : A) : T i (basis p (Ordered.fill c s w i) 0) = T i (basis p (w i) 0) := by
      by_cases hi : i ∈ s
      · simp only [T,onRows,hi,ite_true,← Tensor.odd_pad,Tensor.odd,
          ContinuousLinearMap.comp_apply,Tensor.relabel_basis]
      · rw [Ordered.fill,ite_eq_right hi]
    unfold F common
    rw [branch_constant,branch_constant]
    exact congrArg (fun z : A → Coeffs p J J =>
      Silent.Tate.diagonal (rowProduct (B := fun _ => J) σ z)) (funext h)
  exact DFunLike.congr_fun he x

theorem assembled_mask (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (c : J) (U : Operator p J J) (V : Operator p Unit J) :
    (assembled σ τ hq ha U ((relation c).pad V)).comp (mask p A c) =
      assembled σ τ hq ha U ((relation c).pad V) := by
  apply ext_put
  intro s x
  rw [ContinuousLinearMap.comp_apply,mask,signed_one,assembled,signed_put,signed_put,
    common_mask]

lemma assembled_ground (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U V : Operator p J J) (x : Shell.Space p A J) :
    assembled σ τ hq ha U V (degreeSign (put ∅ x)) =
      put ∅ (common σ τ hq ha (fun _ => U) x) := by
  rw [degreeSign_put,card_empty,pow_zero,one_smul,assembled,signed_put]
  have he : onRows U V (∅ : Finset A) = fun _ => U := by funext i; simp [onRows]
  simp [twist,Digits.send,he]

omit [LinearOrder A] in
lemma common_nuclear (σ : Perm A) (τ : Perm J) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U : Operator p J J) :
    IsNuclear (common σ τ hq.le ha (fun _ => U)) :=
  (branch_trace τ (fun e => Silent.Tate.diagonal (productColumns (B := fun _ => J) σ
    (fun _ x => U (basis p x 0)) e)) hq ha).1

theorem trace_ground (σ : Perm A) (τ : Perm J) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U V : Operator p J J) (c : J) :
    nuclearTrace (((assembled σ τ hq.le ha U V).comp degreeSign).comp (ground p A c)) =
      nuclearTrace ((Shell.P p A c).comp
        ((common σ τ hq.le ha (fun _ => U)).comp (Shell.P p A c))) := by
  let P := Shell.P p A c
  let C := common σ τ hq.le ha (fun _ => U)
  let L := (put (∅ : Finset A)).comp (C.comp P)
  let R := P.comp (get (∅ : Finset A))
  have hn : IsNuclear C := common_nuclear σ τ hq ha U
  have hl : IsNuclear L := (hn.comp_right P).comp_left _
  have he : ((assembled σ τ hq.le ha U V).comp degreeSign).comp (ground p A c) = L.comp R := by
    apply ContinuousLinearMap.ext
    intro x
    have hi : P (P (get ∅ x)) = P (get ∅ x) := DFunLike.congr_fun (Shell.P_sq p A c) _
    simp only [ContinuousLinearMap.comp_apply,ground_apply,assembled_ground,L,R]
    exact congrArg (fun y => put (∅ : Finset A) (C y)) hi.symm
  rw [he,nuclearTrace_comp_comm hl]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  change P (get (∅ : Finset A) (put ∅ (C (P x)))) = P (C (P x))
  rw [get_put]

variable {B : Type} [Fintype B] {d k : ℕ}
  {π : Perm (Option B)} {b : Option B → ℂ_[p]}
  {U : Operator p (Option B) (Option B)} {V : Operator p Unit (Option B)}

set_option maxHeartbeats 700000 in
theorem compare (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    let T := assembled (1 : Perm A) π hq.le ha U ((relation none).pad V)
    let Q := projector (E := Option B) (J := Option B) (markedAction e) (markSign p d k)
    nuclearTrace (Q.comp (T.comp degreeSign)) =
      nuclearTrace (Q.comp ((T.comp degreeSign).comp (ground p A none))) := by
  intro T Q
  let D := boundary p A (Option B)
  let F := T.comp degreeSign
  let E := ground p A (none : Option B)
  have hn : IsNuclear T := assembled_nuclear 1 π hq ha _ _
  have hf : IsNuclear F := hn.comp_right _
  have hc (x) : F (D x) = -D (F x) := by
    change T (degreeSign (boundary p A _ x)) = -D (T (degreeSign x))
    rw [anti,map_neg]
    exact congrArg Neg.neg (chain 1 hq.le ha hu hv h (degreeSign x)).symm
  have hz := trace_anticommute hf (square (p := p) (A := A) (B := B))
    (remainder_chain e none) hc (cutoff_top A _) boundary_cut (truncated_exact e hd)
  have hg : T.comp degreeSign = degreeSign.comp T := signed_grade _ _
  have ht : Q.comp T = T.comp Q :=
    projector_assembled _ _ hq.le ha hu ((relation none).pad_semilinear hv)
  have hqg : Q.comp degreeSign = degreeSign.comp Q := by
    apply ContinuousLinearMap.ext
    intro x
    refine Nuclear.average_commute
      (characterAction (E := Option B) (J := Option B) (markedAction e) (markSign p d k))
      (characterAction (markedAction e) (markSign p d k))
      (degreeSign : CubeOp p A (Option B) (Option B)).toLinearMap ?_ x
    intro g y
    change markSign p d k g • Silent.Tate.action (markedAction e g) (degreeSign y) =
      degreeSign (markSign p d k g • Silent.Tate.action (markedAction e g) y)
    rw [map_smul]
    exact congrArg (markSign p d k g • ·)
      (DFunLike.congr_fun (signed_grade (markedAction e g)
        (fun _ => (reorder (markedAction e g) : Operator p (A → Option B) (Option B)))) y)
  have hm : T.comp (mask p A none) = T := assembled_mask _ _ hq.le ha _ _ _
  have hfm (x : Total p A (Option B)) : F (marked p e none x) = Q (F x) := by
    change T (degreeSign (Q (mask p A none x))) = Q (T (degreeSign x))
    have eq₁ (z) : degreeSign (Q z) = Q (degreeSign z) := DFunLike.congr_fun hqg.symm z
    have eq₂ (z) : T (Q z) = Q (T z) := DFunLike.congr_fun ht.symm z
    have eq₃ (z) : T (degreeSign z) = degreeSign (T z) := DFunLike.congr_fun hg z
    have eq₄ (z) : T (mask p A none z) = T z := DFunLike.congr_fun hm z
    rw [eq₁,eq₂,eq₃,eq₄,eq₃]
  have he : F.comp (remainder p e none) = Q.comp F - Q.comp (F.comp E) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply,remainder_apply,hfm,map_sub,map_sub]
    rfl
  rw [he,nuclearTrace_sub (hf.comp_left Q) ((hf.comp_right E).comp_left Q),
    sub_eq_zero] at hz
  exact hz

variable [DecidableEq B]

set_option maxHeartbeats 700000 in
theorem super_saturated (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, markSign p d k g * superTrace (markedAction e g) π hq.le ha U ((relation none).pad V)) /
        (Fintype.card (Marks d k) : ℂ_[p]) =
      (∑ g, markSign p d k g * nuclearTrace ((Shell.P p A none).comp
        ((common (markedAction e g) π hq.le ha (fun _ => U)).comp (Shell.P p A none)))) /
        (Fintype.card (Marks d k) : ℂ_[p]) := by
  have hn := assembled_nuclear (1 : Perm A) π hq ha U ((relation none).pad V)
  have hf := hn.comp_right degreeSign
  have ho := (relation (none : Option B)).pad_semilinear hv
  refine Eq.trans ?_ ((compare e hd hq ha hu hv h).trans ?_)
  · refine Eq.trans ?_ (projected_trace (markedAction e) (markSign p d k) hf).symm
    refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
    refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
    exact (trace_assembled (markedAction e g) π hq ha U ((relation none).pad V)).symm.trans
      (action_trace (markedAction e g) hq.le ha hu ho).symm
  · refine (projected_trace (markedAction e) (markSign p d k)
      (hf.comp_right (ground p A none))).trans ?_
    refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
    refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
    rw [← ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc,
      action_assembled _ _ hq.le ha hu ho,mul_one]
    exact trace_ground _ π hq ha U ((relation none).pad V) none

omit [LinearOrder A] in
lemma right_projection (c : J) (C : Operator p (A → J) J) (hn : IsNuclear C) :
    nuclearTrace ((Shell.P p A c).comp (C.comp (Shell.P p A c))) =
      nuclearTrace ((Shell.P p A c).comp C) := by
  rw [← ContinuousLinearMap.comp_assoc,nuclearTrace_comp_comm (hn.comp_left (Shell.P p A c))]
  apply congrArg nuclearTrace
  apply ContinuousLinearMap.ext
  intro x
  exact (Shell.splitting p A c).idem (C x)

set_option maxHeartbeats 700000 in
theorem super_projected (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, markSign p d k g * superTrace (markedAction e g) π hq.le ha U ((relation none).pad V)) /
        (Fintype.card (Marks d k) : ℂ_[p]) =
      (∑ g, markSign p d k g * nuclearTrace ((Shell.P p A none).comp
        (common (markedAction e g) π hq.le ha (fun _ => U)))) /
        (Fintype.card (Marks d k) : ℂ_[p]) := by
  refine (super_saturated e hd hq ha hu hv h).trans ?_
  refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
  refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
  exact right_projection none _ (common_nuclear (markedAction e g) π hq ha U)

set_option maxHeartbeats 600000 in
theorem super_character (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, Tensor.chi p g * superTrace (Tensor.onRows e g) π hq.le ha U ((relation none).pad V)) =
      ∑ g, Tensor.chi p g * nuclearTrace ((Shell.P p A none).comp
        (common (Tensor.onRows e g) π hq.le ha (fun _ => U))) := by
  simp only [Tensor.chi,div_mul_eq_mul_div,← Finset.sum_div]
  exact super_projected e hd hq ha hu hv h

end GpFruit.Rank.Facial
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPDimension
section
-- Adapted from DswStepPerturbedSawinSum/Characters by @xiao-qiu-qiu 10423e4295.

/- RankDimension -/
section
section
open GammaDwork Finset GpFruit.Fiber GpFruit.Silent.Tate
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J E : Type} [LinearOrder A] [Fintype A] [Fintype J]

def height (x : (Finset A × E) × (J →₀ ℕ)) := x.1.1.card + x.2.degree

/- Select the two gradings independently. The differential has
bidegree zero in total height and minus one in chain degree. -/
def face (p : ℕ) [Fact p.Prime] (A J : Type) (h l : ℕ) : CubeOp p A J J :=
  (Shell.layer p height h).comp (Shell.layer p (fun z => z.1.1.card) l)

lemma layer_basis (f : E × (J →₀ ℕ) → ℕ) (h : ℕ) (e : E) (m : J →₀ ℕ) :
    Shell.layer p f h (basis p e m) =
      if f (e,m) = h then basis p e m else 0 :=
  Shell.layer_point f h (e,m)

lemma face_basis (h l : ℕ) (s : Finset A) (e : A → J) (m : J →₀ ℕ) :
    face p A J h l (basis p (s,e) m) =
      if s.card = l ∧ s.card + m.degree = h then basis p (s,e) m else 0 := by
  rw [face,ContinuousLinearMap.comp_apply,layer_basis]
  by_cases hs : s.card = l
  · rw [ite_eq_left hs,layer_basis,height]
    simp only [hs,true_and]
  · rw [ite_eq_right hs,map_zero,ite_eq_right (fun hm => hs hm.1)]

lemma get_face (h l : ℕ) (s : Finset A) (x : Total p A J) :
    get s (face p A J h l x) = if s.card = l then
      Shell.layer p (fun z => s.card + z.2.degree) h (get s x) else 0 := by
  let S : Shell.Space p A J →L[ℂ_[p]] Shell.Space p A J :=
    if s.card = l then Shell.layer p (fun z => s.card + z.2.degree) h else 0
  have he : (get s).comp (face p A J h l) = S.comp (get s) := by
    apply ext_basis
    rintro ⟨t,e⟩ m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,face_basis,← put_basis]
    by_cases ht : s = t
    · subst t
      rw [get_put]
      by_cases hs : s.card = l
      · simp only [hs,true_and,S,ite_true,layer_basis]
        split <;> simp only [get_put,map_zero]
      · simp [S,hs]
    split <;> simp only [get_put_ne ht,map_zero]
  have he' : get s (face p A J h l x) = S (get s x) := DFunLike.congr_fun he x
  rw [he']
  by_cases hs : s.card = l <;> simp [S,hs]

lemma shift_layer (h : ℕ) {s : Finset A} {i : A} (hi : i ∉ s) (x : Shell.Space p A J) :
    Shell.insertOp p i (Shell.layer p (fun z => (insert i s).card + z.2.degree) h x) =
      Shell.layer p (fun z => s.card + z.2.degree) h (Shell.insertOp p i x) := by
  have he : (Shell.insertOp p i).comp
      (Shell.layer p (fun z => (insert i s).card + z.2.degree) h) =
        (Shell.layer p (fun z => s.card + z.2.degree) h).comp
          (Shell.insertOp p (J := J) i) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,layer_basis,
      Shell.insert_basis,map_sum,card_insert_of_notMem hi]
    have hh (j : J) : s.card + (m + Finsupp.single j 1).degree = s.card+1+m.degree := by
      rw [map_add,Finsupp.degree_single]
      omega
    simp only [layer_basis,hh]
    split <;> simp [Shell.insert_basis]
  exact DFunLike.congr_fun he x

theorem boundary_face (h l : ℕ) (x : Total p A J) :
    boundary p A J (face p A J h (l+1) x) = face p A J h l (boundary p A J x) := by
  apply ext
  intro s
  rw [get_face,get_boundary,get_boundary]
  by_cases hs : s.card = l
  · rw [ite_eq_left hs,map_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi,ite_eq_left hi,map_zero]
    rw [ite_eq_right hi,ite_eq_right hi,get_face,ite_eq_left (by rw [card_insert_of_notMem hi,hs]),
      map_smul,shift_layer h hi]
  rw [ite_eq_right hs]
  apply sum_eq_zero
  intro i _
  split
  · rfl
  · rename_i hi
    rw [get_face,ite_eq_right (by rw [card_insert_of_notMem hi]; omega),map_zero,smul_zero]

lemma face_start (h : ℕ) (x : Total p A J) :
    face p A J h 0 x = put ∅ (Shell.layer p Shell.degree h (get ∅ x)) := by
  apply ext
  intro s
  rw [get_face]
  by_cases hs : s = ∅
  · subst s
    rw [card_empty,ite_eq_left rfl,get_put]
    simp only [zero_add] <;> rfl
  rw [ite_eq_right (mt card_eq_zero.mp hs),get_put_ne hs]

lemma face_above (h l : ℕ) (x : Total p A J) :
    get ∅ (face p A J h (l+1) x) = 0 := by
  rw [get_face,card_empty,ite_eq_right (Nat.succ_ne_zero _).symm]

lemma cut_face (h l : ℕ) (x : Total p A J) :
    truncProj (cutoff A J h) (face p A J h l x) = face p A J h l x := by
  have he : (truncProj (cutoff A J h)).comp (face p A J h l) = face p A J h l := by
    apply ext_basis
    rintro ⟨s,e⟩ m
    rw [ContinuousLinearMap.comp_apply,face_basis]
    split
    · rename_i hh
      simp only [trunc_basis,cutoff,limit_mem,ite_eq_left hh.2.le]
    · rw [map_zero]
  exact DFunLike.congr_fun he x

lemma face_cut (h l : ℕ) (x : Total p A J) :
    face p A J h l (truncProj (cutoff A J h) x) = face p A J h l x := by
  have he : (face p A J h l).comp (truncProj (cutoff A J h)) = face p A J h l := by
    apply ext_basis
    rintro ⟨s,e⟩ m
    simp only [ContinuousLinearMap.comp_apply,trunc_basis,cutoff,limit_mem]
    split
    · rfl
    · rename_i hn
      rw [map_zero,face_basis,ite_eq_right (fun hh => hn hh.2.le)]
  exact DFunLike.congr_fun he x

end GpFruit.Rank.Facial
end
end

section
open GammaDwork Finset Module GpFruit.Fiber GpFruit.Silent.Tate
open GpFruit.Word.Slots (Relation relationAction relation_single)
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A B : Type} [LinearOrder A] [Fintype A]
  [Fintype B] {d k h l : ℕ}

def vector (p : ℕ) [Fact p.Prime] (z : Relation A B h l) : Total p A (Option B) :=
  basis p (z.s,z.letter) z.v

def place (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B] (h l : ℕ) :
    (Relation A B h l → ℂ_[p]) →ₗ[ℂ_[p]] Total p A (Option B) where
  toFun f := ∑ z, f z • vector p z
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,
    RingHom.id_apply,smul_eq_mul]

lemma place_apply (f : Relation A B h l → ℂ_[p]) :
    place p A B h l f = ∑ z, f z • vector p z := rfl

lemma place_single (z : Relation A B h l) :
    place p A B h l (Pi.single z 1) = vector p z := by
  rw [place_apply,sum_eq_single z]
  · rw [Pi.single_eq_same,one_smul]
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht,zero_smul]
  · simp

lemma place_coord (f : Relation A B h l → ℂ_[p]) (z : Relation A B h l) :
    place p A B h l f ((z.s,z.letter),z.v) = f z := by
  rw [place_apply,WeightedC0.sum_apply,sum_eq_single z]
  · simp [vector,WeightedC0.smul_apply,basis_apply]
  · intro t _ ht
    have hn : ¬((z.s,z.letter) = (t.s,t.letter) ∧ z.v = t.v) := by
      rintro ⟨he,hv⟩
      exact ht (Relation.ext (Prod.mk.inj he).1 (Prod.mk.inj he).2 hv).symm
    rw [WeightedC0.smul_apply,vector,basis_apply,ite_eq_right hn,mul_zero]
  · simp

theorem place_inj : Function.Injective (place p A B h l) := by
  intro f g he
  funext z
  rw [← place_coord f,← place_coord g,he]

lemma face_place (f : Relation A B h l → ℂ_[p]) :
    face p A _ h l (place p A B h l f) = place p A B h l f := by
  rw [place_apply,map_sum]
  apply sum_congr rfl
  intro z _
  rw [map_smul,vector,face_basis,ite_eq_left ⟨z.size,by rw [z.size,z.height]⟩]

lemma mask_basis (s : Finset A) (e : A → Option B) (m : Option B →₀ ℕ) :
    mask p A none (basis p (s,e) m) = basis p (s,Ordered.fill none s e) m := by
  rw [← put_basis,mask,signed_one,Tensor.relabel_basis,put_basis]

lemma mask_vector (z : Relation A B h l) :
    mask p A none (vector p z) = vector p z := by
  have hv : Ordered.fill none z.s z.letter = z.letter := by
    funext i
    by_cases hi : i ∈ z.s
    · simp [Ordered.fill,hi,z.forced i hi]
    · simp [Ordered.fill,hi]
  rw [vector,mask_basis,hv]

variable (e : A ≃ Fin d ⊕ Fin k)

lemma mark_vector (z : Relation A B h l) :
    marked p e none (vector p z) =
      place p A B h l ((relationAction ℂ_[p] e B h l).project (Pi.single z 1)) := by
  rw [marked,ContinuousLinearMap.comp_apply,mask_vector,projector,Nuclear.average_apply,
    Word.Slots.Signed.project_apply,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [relation_single,map_smul,place_single,characterAction,ContinuousLinearMap.smul_apply,
    Silent.Tate.action,vector,← put_basis,signed_put,reorder_basis,put_basis,smul_smul]
  rfl

lemma mark_place (f : Relation A B h l → ℂ_[p]) :
    marked p e none (place p A B h l f) =
      place p A B h l ((relationAction ℂ_[p] e B h l).project f) := by
  have hh : f = ∑ z, f z • (Pi.single z 1 : Relation A B h l → ℂ_[p]) := by
    funext z
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_lhs => rw [place_apply,map_sum]
  conv_rhs => rw [hh,map_sum,map_sum]
  apply sum_congr rfl
  intro z _
  rw [map_smul,mark_vector,map_smul,map_smul]

def cell (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h l : ℕ) :
    Submodule ℂ_[p] (Total p A (Option B)) :=
  (relationAction ℂ_[p] e B h l).component.map (place p A B h l)

theorem cell_rank (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type)
    [Fintype B] (h l : ℕ) :
    finrank ℂ_[p] (cell p e B h l) =
      finrank ℂ_[p] (relationAction ℂ_[p] e B h l).component :=
  (Submodule.equivMapOfInjective (place p A B h l) place_inj
    (relationAction ℂ_[p] e B h l).component).symm.finrank_eq

lemma cell_finite (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h l : ℕ) : Module.Finite ℂ_[p] (cell p e B h l) := by
  exact Module.Finite.equiv (Submodule.equivMapOfInjective (place p A B h l) place_inj
    (relationAction ℂ_[p] e B h l).component)

lemma cell_top (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type)
    [Fintype B] (h : ℕ) : cell p e B h (d+2) = ⊥ := by
  rw [cell,← Word.Slots.Signed.project_range,Word.Slots.relation_top ℂ_[p] e B h (d+2) (by omega),
    LinearMap.range_zero,Submodule.map_bot]

lemma mark_basis_mem (h l : ℕ) (s : Finset A) (w : A → Option B) (m : Option B →₀ ℕ) :
    marked p e none (face p A _ h l (basis p (s,w) m)) ∈ cell p e B h l := by
  rw [face_basis]
  split
  · rename_i hh
    let z : Relation A B h l :=
      ⟨s,Ordered.fill none s w,m,hh.1,fun _ hi => by simp [Ordered.fill,hi],by rw [← hh.1]; exact hh.2⟩
    have he : mask p A (none : Option B) (basis p (s,w) m) = vector p z := mask_basis s w m
    have hz : marked p e none (basis p (s,w) m) = marked p e none (vector p z) := by
      rw [marked,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,mask_vector]
    rw [hz,mark_vector]
    exact ⟨_,(relationAction ℂ_[p] e B h l).project_mem _,rfl⟩
  · rw [map_zero]
    exact zero_mem _

lemma mark_mem (h l : ℕ) (x : Total p A (Option B)) :
    marked p e none (face p A _ h l x) ∈ cell p e B h l := by
  let t := cutoff A (Option B) h
  have he : truncProj t x = ∑ i ∈ t, x i • basis p i.1 i.2 := by
    apply WeightedC0.ext
    rintro ⟨z,u⟩
    rw [truncProj_apply,WeightedC0.sum_apply]
    have hz (i) (hi : i ≠ (z,u)) : (x i • basis p i.1 i.2) (z,u) = 0 := by
      obtain ⟨w,v⟩ := i
      have hn : ¬(z = w ∧ u = v) := fun hh => hi (Prod.ext hh.1 hh.2).symm
      rw [WeightedC0.smul_apply,basis_apply,ite_eq_right hn,mul_zero]
    by_cases hi : (z,u) ∈ t
    · rw [sum_eq_single_of_mem _ hi (fun i _ hn => hz i hn)]
      simp [hi,WeightedC0.smul_apply,basis_apply]
    rw [ite_eq_right hi]
    exact (sum_eq_zero (fun i hm => hz i (by rintro rfl; exact hi hm))).symm
  rw [← face_cut h l x,show cutoff A (Option B) h = t from rfl,he,map_sum,map_sum]
  apply Submodule.sum_mem
  rintro ⟨⟨s,w⟩,m⟩ _
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ (mark_basis_mem e h l s w m)

theorem mem_cell (h l : ℕ) (x : Total p A (Option B)) :
    x ∈ cell p e B h l ↔ face p A _ h l x = x ∧ marked p e none x = x := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨face_place f,?_⟩
    rw [mark_place,(relationAction ℂ_[p] e B h l).project_fix hf]
  · rintro ⟨hf,hm⟩
    have hz := mark_mem e h l x
    rwa [hf,hm] at hz

end GpFruit.Rank.Facial
end
end

section
open GammaDwork Finset Module GpFruit.Fiber GpFruit.Silent.Tate
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [LinearOrder A]
  [Fintype B] [Fintype J] {d k r h l : ℕ}

abbrev rowAverage (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (J : Type) :
    Operator p (A → J) J :=
  Word.Column.rowMean e p J

abbrev saturated (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h : ℕ) :
    Submodule ℂ_[p] (Shell.Space p A (Option B)) :=
  Word.Column.shellImage e p B h

variable (e : A ≃ Fin d ⊕ Fin k)

theorem shell_average (c : J) :
    (Shell.P p A c).comp (rowAverage p e J) =
      Nuclear.average (fun g => markSign p d k g • shellAction p c (markedAction e g)) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,rowAverage,Word.Column.rowMean,Nuclear.average_apply,map_smul,map_sum,
    Nuclear.average_apply]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply]
  rfl

theorem quotient_range (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) :
    LinearMap.range (characterQuotient (markedAction e) (markSign p d k) h B) =
      saturated p e B h :=
  characterQuotient_range (markedAction e) (markSign p d k) h B

lemma mark_empty (c : J) (x : Shell.Space p A J) :
    marked p e c (put ∅ x) = put ∅ (rowAverage p e J x) := by
  have hm : mask p A c (put ∅ x) = put ∅ x := by
    have hi : Tensor.relabel p J (Ordered.fill c (∅ : Finset A)) =
        (1 : Operator p (A → J) J) := by
      apply ext_basis
      intro w m
      rw [Tensor.relabel_basis]
      have he : Ordered.fill c (∅ : Finset A) w = w := by funext i; simp [Ordered.fill]
      rw [he]
      rfl
    rw [mask,signed_one,hi]
    rfl
  rw [marked,ContinuousLinearMap.comp_apply,hm,projector,Nuclear.average_apply,
    rowAverage,Word.Column.rowMean,Nuclear.average_apply,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [characterAction,ContinuousLinearMap.smul_apply,Silent.Tate.action,signed_put,
    ContinuousLinearMap.smul_apply,map_smul]
  simp [twist,Digits.send,markSign,markedAction,Word.Slots.char,Word.Slots.perm]

lemma ground_image (h : ℕ) :
    (cell p e B h 0).map (ground p A none).toLinearMap =
      (saturated p e B h).map (put (∅ : Finset A)).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h 0 x).mp hx
    refine ⟨_,⟨get ∅ x,rfl⟩,?_⟩
    change put ∅ (Shell.P p A none (rowAverage p e (Option B)
      (Shell.layer p Shell.degree h (get ∅ x)))) = ground p A none x
    have he : marked p e none (face p A _ h 0 x) = x := by rw [hf,hm]
    rw [face_start,mark_empty] at he
    conv_rhs => rw [← he,ground_apply,get_put]
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨_,mark_mem e h 0 (put ∅ z),?_⟩
    change ground p A none (marked p e none (face p A _ h 0 (put ∅ z))) =
      put ∅ (Shell.P p A none (rowAverage p e (Option B) (Shell.layer p Shell.degree h z)))
    rw [face_start,get_put,mark_empty,ground_apply,get_put]

def groundEquiv (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) :
    ((cell p e B h 0).map (ground p A none).toLinearMap) ≃ₗ[ℂ_[p]]
      (saturated p e B h) := by
  have hi : Function.Injective
      (put (∅ : Finset A) : Shell.Space p A (Option B) →L[ℂ_[p]] Total p A (Option B)) := by
    intro x y he
    rw [← get_put (∅ : Finset A) x,he,get_put]
  rw [ground_image]
  exact (Submodule.equivMapOfInjective (put (∅ : Finset A)).toLinearMap hi
    (saturated p e B h)).symm

theorem saturated_finite (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) : Module.Finite ℂ_[p] (saturated p e B h) := by
  letI := cell_finite p e B h 0
  exact Module.Finite.equiv (groundEquiv p e B h)

lemma ground_rank (h : ℕ) :
    finrank ℂ_[p] ((cell p e B h 0).map (ground p A none).toLinearMap) =
      finrank ℂ_[p] (saturated p e B h) :=
  (groundEquiv p e B h).finrank_eq

def out (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [LinearOrder A] [Fintype B] :
    ℕ → CubeOp p A (Option B) (Option B)
  | 0 => ground p A none
  | _+1 => boundary p A (Option B)

lemma out_zero {x : Total p A (Option B)} (hx : x ∈ cell p e B h l) :
    out p A B l x = 0 ↔ boundary p A _ x = 0 ∧ ground p A none x = 0 := by
  have hf := ((mem_cell e h l x).mp hx).1
  cases l with
  | zero =>
    have he : boundary p A _ x = 0 := by rw [← hf,face_start,boundary_ground]
    rw [out,and_iff_right he]
  | succ i =>
    have he : ground p A none x = 0 := by
      rw [← hf,ground_apply,face_above,map_zero,map_zero]
    rw [out,and_iff_left he]

theorem cell_exact (hd : d < Fintype.card B) (h l : ℕ) :
    cell p e B h l ⊓ LinearMap.ker (out p A B l).toLinearMap =
      (cell p e B h (l+1)).map (boundary p A (Option B)).toLinearMap := by
  apply le_antisymm
  · rintro x ⟨hx,he⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h l x).mp hx
    obtain ⟨hdx,hgx⟩ := (out_zero e hx).mp (LinearMap.mem_ker.mp he)
    obtain ⟨y,hy⟩ := truncated_exact e hd h x hdx
    have ht : truncProj (cutoff A (Option B) h) x = x := by rw [← hf,cut_face]
    rw [ht,remainder_apply,hgx,sub_zero,hm] at hy
    refine ⟨_,mark_mem e h (l+1) y,?_⟩
    change boundary p A _ (marked p e none (face p A _ h (l+1) y)) = x
    rw [marked_chain,boundary_face,hy,hf,hm]
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h (l+1) y).mp hy
    have hz : boundary p A _ y ∈ cell p e B h l := by
      apply (mem_cell e h l _).mpr
      constructor
      · rw [← boundary_face,hf]
      · rw [← marked_chain,hm]
    exact ⟨hz,LinearMap.mem_ker.mpr ((out_zero e hz).mpr ⟨square y,ground_zero none y⟩)⟩

lemma image_nullity {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) [Module.Finite K S] (f : Module.End K V) :
    finrank K S = finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f : Submodule K V) := by
  let F := f.comp S.subtype
  have hr : LinearMap.range F = S.map f := by
    unfold F
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : (LinearMap.ker F).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · rintro ⟨hx,hz⟩
      exact ⟨⟨x,hx⟩,hz,rfl⟩
  rw [← hr,← hk,Submodule.finrank_map_subtype_eq,F.finrank_range_add_finrank_ker]

lemma cancel_adjacent (f : ℕ → ℤ) (L : ℕ) :
    (∑ i ∈ range L, (-1 : ℤ)^i * (f i + f (i+1))) = f 0 - (-1 : ℤ)^L * f L := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem saturated_euler (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (saturated p e B h) : ℤ) =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l *
        finrank ℂ_[p] (Word.Slots.relationAction ℂ_[p] e B h l).component := by
  let f := fun i => (finrank ℂ_[p] ((cell p e B h i).map (out p A B i).toLinearMap) : ℤ)
  have hi (i : ℕ) : (finrank ℂ_[p] (Word.Slots.relationAction ℂ_[p] e B h i).component : ℤ) =
      f i + f (i+1) := by
    letI := cell_finite p e B h i
    rw [← cell_rank p e B h i,image_nullity (cell p e B h i) (out p A B i).toLinearMap,
      cell_exact (p := p) e hd h i,Nat.cast_add] <;> rfl
  have hz : f (d+2) = 0 := by
    have he : (cell p e B h (d+2)).map (out p A B (d+2)).toLinearMap = ⊥ := by
      rw [cell_top p e B h,Submodule.map_bot]
    exact (congrArg (fun S : Submodule ℂ_[p] (Total p A (Option B)) =>
      (finrank ℂ_[p] S : ℤ)) he).trans (by simp)
  simp_rw [hi]
  rw [cancel_adjacent,hz,mul_zero,sub_zero]
  exact congrArg (fun i : ℕ => (i : ℤ)) (ground_rank (p := p) (B := B) e h).symm

theorem saturated_dimension (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (saturated p e B h) : ℤ) =
      layerTerm r (Fintype.card B) d 0 h 0 := by
  rw [saturated_euler p e B hd,Word.Slots.relation_euler ℂ_[p] e B]

theorem quotient_dimension (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (LinearMap.range
      (characterQuotient (markedAction e) (markSign p d (r-d)) h B)) : ℤ) =
        layerTerm r (Fintype.card B) d 0 h 0 := by
  rw [quotient_range,saturated_dimension (r := r) p e B hd]

theorem word_ground (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B J : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    Word.Column.GroundRank e J ℂ_[p] B h :=
  Word.Column.ground_of_shell e J p (saturated_dimension (r := r) p e B hd h)

end GpFruit.Rank.Facial
end
end
end

end
