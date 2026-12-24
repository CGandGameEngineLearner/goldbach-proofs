import Conjectures.Goldbach.DswStepGammaProgression.LevelRank
import Conjectures.Goldbach.DswStepGammaProgression.Residue

/- AtZero -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word Silent.Tate
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {F : Sheet p A B 0 →L[ℂ_[p]] V}
variable [LinearOrder (Option B)] [LinearOrder A] {e' : A ≃ Fin d ⊕ Fin (r-d)}

theorem Witness.at_zero (H : Witness e' hb S 0 F)
    (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B) :
    Nuclear.Within F.toLinearMap.range
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  let φ := (padicValSubring p).subtype
  apply bounded_spans
  intro h
  obtain ⟨hf,hm⟩ := Witness.levels (β:=0) H h
  exact ⟨hf,hm.trans (Full.sum_bound e' Fintype.card_option hr hd
    (Fiber.Symbol.alpha_nodes φ S) (Or.inr rfl) (stencil_correct hb S φ) (range h))⟩

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma Witness.annul (H : Witness e hb S 0 F) (i : Option B) (x : Sheet p A B 1) :
    F (startM A hb S (some i) x) = 0 := by
  rw [H.2,Pi.zero_apply,zero_smul]

def along (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype B] (t : ℕ) : Maps p A B t t :=
  ∑ i : Option B, mulVar i

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma along_move (i : Option (Option B)) (x : Sheet p A B 1) :
    along p A B 0 (startM A hb S i x) =
      startM A hb S i (along p A B 1 x) +
       if i = none then 0 else startM A hb S i x := by
  simp only [along,sum_apply,var_plain,sum_add_distrib,map_sum]
  cases i <;> simp

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma Witness.along_zero (H : Witness e hb S 0 F) :
    Witness e hb S 0 (F.comp (along p A B 0)) := by
  constructor
  · intro x hx
    rw [ContinuousLinearMap.comp_apply,along,sum_apply,map_sum]
    exact sum_eq_zero fun i _ => H.1 _ (var_project e i _ hx)
  intro i x
  rw [ContinuousLinearMap.comp_apply,along_move,ite_eq_right (by simp),map_add,
    H.annul,H.annul,add_zero,Pi.zero_apply,zero_smul]

namespace Center
variable (e hb S)

def cut : Submodule ℂ_[p] (Sheet p A B 0) :=
  (LinearMap.ker (project e p B 0).toLinearMap ⊔
    ⨆ i, LinearMap.range (startM A hb S (some i)).toLinearMap).topologicalClosure

instance closed : IsClosed (cut e hb S : Set (Sheet p A B 0)) := isClosed_closure

abbrev Fiber := Sheet p A B 0 ⧸ cut e hb S

def out : Sheet p A B 0 →L[ℂ_[p]] Fiber e hb S := (cut e hb S).mkQL

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma origin : Witness e hb S 0 (out e hb S) := by
  constructor
  · intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.le_topologicalClosure _ (Submodule.mem_sup_left hx)
  intro i x
  rw [Pi.zero_apply,zero_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.le_topologicalClosure
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨x,rfl⟩)

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma annihilates (H : Witness e hb S 0 F) :
    cut e hb S ≤ LinearMap.ker F.toLinearMap := by
  refine Submodule.topologicalClosure_minimal _ ?_ F.isClosed_ker
  refine sup_le (fun x hx => H.1 x hx) (iSup_le fun i => ?_)
  rintro _ ⟨x,rfl⟩
  exact H.annul i x

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma stable : cut e hb S ≤ Submodule.comap (along p A B 0).toLinearMap (cut e hb S) := by
  intro x hx
  change along p A B 0 x ∈ cut e hb S
  exact (Submodule.Quotient.mk_eq_zero (cut e hb S)).mp
    (annihilates e hb S (origin e hb S).along_zero hx)

def action : Module.End ℂ_[p] (Fiber e hb S) :=
  Submodule.mapQ _ _ (along p A B 0).toLinearMap (stable e hb S)

lemma bound (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (e' : A ≃ Fin d ⊕ Fin (r-d)) :
    Nuclear.Within (⊤ : Submodule ℂ_[p] (Fiber e' hb S))
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  have hu := (origin e' hb S).at_zero hr hd
  rwa [LinearMap.range_eq_top.mpr (show Function.Surjective (out e' hb S).toLinearMap from
    (cut e' hb S).mkQ_surjective)] at hu

lemma exceptional (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (e' : A ≃ Fin d ⊕ Fin (r-d)) :
    Set.Finite {z : ℂ_[p] | (action e' hb S).HasEigenvalue z} := by
  obtain ⟨hfin,_⟩ := bound hb S hr hd e'
  let _ : FiniteDimensional ℂ_[p] (Fiber e' hb S) :=
    FiniteDimensional.of_injective (LinearMap.id.codRestrict
      (⊤ : Submodule ℂ_[p] (Fiber e' hb S)) (fun _ => Submodule.mem_top))
        (fun _ _ he => congrArg Subtype.val he)
  exact (action e' hb S).finite_hasEigenvalue

omit [LinearOrder (Option B)] [LinearOrder A] in
lemma indicial {x : Sheet p A B 0} {z : ℂ_[p]}
    (he : ¬ (action e hb S).HasEigenvalue z)
    (hx : along p A B 0 x - z • x ∈ cut e hb S) : x ∈ cut e hb S := by
  apply (Submodule.Quotient.mk_eq_zero (cut e hb S)).mp
  by_contra hh
  apply he
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hh⟩
  have ht := (Submodule.Quotient.mk_eq_zero (cut e hb S)).mpr hx
  change (cut e hb S).mkQ (along p A B 0 x - z • x) = 0 at ht
  rw [map_sub,map_smul,sub_eq_zero] at ht
  exact ht
end Center
end GpFruit.Stage
end
end

/- Kummer -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

open Mahler
variable {Q M b m n : ℕ} {A B C : Type}
variable {W : Window p B} {d : B} {D : Endo p w} {φ : Dual p w}
variable {F : Family p w A} {z : ℂ_[p]} {L : Dual p (cross W.w w)}
namespace Family

def twist (F : Family p w A) (a : ℕ) : Family p w A := ⟨fun x => F.ex x + a, F.op, F.nu⟩

def offset (D : Endo p w) (y : ℂ_[p]) := D - y • (1:Endo p w)

lemma offset_norm {y : ℂ_[p]} (hD : ‖D‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖offset D y‖ ≤ 1 := by
  rw [offset,sub_eq_add_neg]
  refine (op_ultra _ _).trans (max_le hD ?_)
  rw [norm_neg,norm_smul]
  exact one_bound hy (norm_nonneg _) ContinuousLinearMap.norm_id_le

lemma Covariant.twist {y : ℂ_[p]} (h : F.Covariant Q D)
    (hy : ‖y‖ ≤ 1) {a : ℕ} (he : (a:ℂ_[p]) = ((Q:ℂ_[p])-1)*y) :
    (F.twist a).Covariant Q (offset D y) := by
  refine ⟨offset_norm h.norm hy,h.short,fun i x => ?_⟩
  simp only [Family.twist,offset,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,
    h.rule,digit,add_apply,Nat.cast_add,he]
  module

def turns (Q a n : ℕ) := ∑ i ∈ range n, (Q^i)*a

lemma turns_closed (Q a n : ℕ) :
    (Q-1) * turns Q a n = (Q^n-1)*a := by
  by_cases hq : Q = 0
  · subst Q
    cases n <;> simp
  rw [turns,← sum_mul,← mul_assoc]
  congr 1
  have h (n) : (Q-1) * (∑ i ∈ range n, Q^i) + 1 = Q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,add_right_comm,ih,← one_add_mul,
        show 1+(Q-1)=Q by omega,pow_succ']
  exact Nat.eq_sub_of_add_eq (h n)

variable [Fintype A]

lemma twist_at (F : Family p w A) (a : ℕ) (x : ℂ_[p]) :
    (F.twist a).atPoint x = x^a • F.atPoint x := by
  simp only [atPoint,Family.twist,pow_add,Finset.smul_sum,smul_smul,mul_comm (x^a)]

lemma Eigen.twist (h : F.Eigen φ z) (a : ℕ) : (F.twist a).Eigen φ z := by
  intro x
  rw [twist_at,one_pow,one_smul,h]

lemma twist_sampled (F : Family p w A) (Q a n : ℕ) (x : ℂ_[p]) :
    (F.twist a).sampled Q x n = x^turns Q a n • F.sampled Q x n := by
  induction n with
  | zero => simp only [sampled,turns,range_zero,sum_empty,pow_zero,one_smul]
  | succ n ih =>
    rw [sampled,twist_at,ih,smul_mul_assoc,mul_smul_comm,smul_smul,sampled,turns,turns,
      sum_range_succ,pow_add,pow_mul,mul_comm ((x^(Q^n))^a)]

lemma twist_trace (F : Family p w A) (Q a n : ℕ) (x : ℂ_[p]) :
    nuclearTrace ((F.twist a).sampled Q x n) =
    x^turns Q a n * nuclearTrace (F.sampled Q x n) := by
  rw [twist_sampled,nuclearTrace_smul]

variable [Fintype C] {G : Family p v C} {ψ : Dual p v} {z' : ℂ_[p]}

lemma Eigen.pair (h : F.Eigen φ z) (k : G.Eigen ψ z') (hf : φ ≠ 0) (hg : ψ ≠ 0) :
    ∃ R : Dual p (cross w v), R ≠ 0 ∧ (F.pairWith G).Eigen R (z*z') := by
  obtain ⟨R,hR⟩ := dual_pair φ ψ
  refine ⟨R,?_,?_⟩
  · intro hn
    have hx : ∃ x, φ x ≠ 0 := by
      by_contra! he
      exact hf (ContinuousLinearMap.ext he)
    have hy : ∃ y, ψ y ≠ 0 := by
      by_contra! he
      exact hg (ContinuousLinearMap.ext he)
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    exact mul_ne_zero hx hy ((hR x y).symm.trans (by rw [hn,zero_apply]))
  have he : R.comp ((F.pairWith G).atPoint 1) = (z*z') • R := by
    apply by_pairs
    intro x y
    rw [ContinuousLinearMap.comp_apply,at_pair,act,hR,h,k,smul_apply,hR,smul_eq_mul]
    ring
  exact fun x => DFunLike.congr_fun he x

theorem Covariant.tensor (h : F.Covariant Q D) (he : F.Eigen φ z) (hf : φ ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    ∃ (J : Type) (v : J → PosReal) (C : Type) (_ : Fintype C)
      (G : Family p v C) (Y : Endo p v) (ψ : Dual p v),
      G.Covariant Q Y ∧ G.Eigen ψ (z^k) ∧ ψ ≠ 0 ∧
      ∀ (x : ℂ_[p]) (n : ℕ), 0 < n →
        nuclearTrace (G.sampled Q x n) = nuclearTrace (F.sampled Q x n) ^ k := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [show Nat.succ 0 = 1 from rfl,pow_one]
    exact ⟨I,w,A,inferInstance,F,D,φ,h,he,hf,fun x n _ => (pow_one _).symm⟩
  | succ k hk ih =>
    obtain ⟨J,v,C,hC,G,Y,ψ,hg,hj,hψ,ht⟩ := ih
    obtain ⟨R,hR,hr⟩ := hj.pair he hψ hf
    refine ⟨J × I,cross v w,C × A,inferInstance,G.pairWith F,joint Y D,R,
      hg.product h,by rwa [pow_succ],hR,fun x n hn => ?_⟩
    rw [sampled_pair,trace (G.sampled_nuclear _ _ hn) (F.sampled_nuclear _ _ hn),ht x n hn,pow_succ]
end Family
end GammaProg.Joint
end
end

/- Avoid -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
open GammaProg.Poles
namespace GammaProg.Joint
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}

open Mahler
variable {Q M b m n : ℕ} {A B C : Type}
variable {W : Window p B} {d : B} {D : Endo p w} {φ : Dual p w}
variable {F : Family p w A} {z : ℂ_[p]} {L : Dual p (cross W.w w)}

namespace Avoid
variable {a c i j l r : ℕ}

def Forbidden (z : ℂ_[p]) (l : ℕ) := l.Prime ∧
  ∃ a j : ℕ, 0 < a ∧ a < l ∧ z = (a:ℂ_[p]) / l - j

lemma unique : Set.Subsingleton {l | Forbidden z l} := by
  intro l hl r hr
  obtain ⟨hl,a,i,ha,hal,he⟩ := hl
  obtain ⟨hr,c,j,hc,hcr,hf⟩ := hr
  have h0 : (l:ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have h1 : (r:ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have heq := he.symm.trans hf
  have hg : a*r+l*(r*j) = l*(c+r*i) := by
    have h : (a:ℂ_[p])*r+l*(r*j) = l*(c+r*i) := by
      field_simp at heq
      linear_combination heq
    exact_mod_cast h
  have hd : l ∣ a*r := by
    have h := dvd_mul_right l (c+r*i)
    rw [← hg] at h
    exact (Nat.dvd_add_iff_left (dvd_mul_right l (r*j))).mpr h
  have hd' := (hl.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt ha hal)
  exact (Nat.prime_dvd_prime_iff_eq hl hr).mp hd'

lemma many {Z : Set ℂ_[p]} (h : Z.Finite) (N : ℕ) :
    ∃ l : ℕ, N < l ∧ l.Prime ∧ ∀ a : ℕ, 0 < a → a < l →
      ∀ j : ℕ, (a:ℂ_[p])/l - j ∉ Z := by
  have hf : Set.Finite (⋃ z ∈ Z, {l | Forbidden z l}) :=
    h.biUnion fun _ _ => unique.finite
  obtain ⟨m,hm⟩ := hf.bddAbove
  obtain ⟨l,hl,hp⟩ := Nat.exists_infinite_primes (max N m+1)
  refine ⟨l,by omega,hp,fun a ha hb j hz => ?_⟩
  have hu : l ≤ m := hm (Set.mem_biUnion hz
    (show l ∈ {n | Forbidden ((a:ℂ_[p])/(l:ℂ_[p]) - (j:ℂ_[p])) n} from ⟨hp,a,j,ha,hb,rfl⟩))
  omega

lemma unit (W : Window p B) (h : W.Size Q) :
    ‖((Q:ℂ_[p])-1)‖ = 1 := by
  rw [norm_sub_rev,sub_eq_add_neg,norm_add_eq_of_norm_lt]
  · simp
  rw [norm_neg,norm_one]
  exact W.small h

lemma realize (W : Window p B) (h : W.Size Q) (hl : 0 < l) (hd : l ∣ Q-1) (a : ℕ) :
    ‖(a:ℂ_[p])/l‖ ≤ 1 ∧ (((Q-1)/l*a:ℕ):ℂ_[p]) = ((Q:ℂ_[p])-1)*((a:ℂ_[p])/l) := by
  have hq := h.big
  have he : (((Q-1)/l*a:ℕ):ℂ_[p]) = ((Q:ℂ_[p])-1)*((a:ℂ_[p])/l) := by
    rw [← Nat.cast_one (R:=ℂ_[p]),← Nat.cast_sub hq.le,
      ← mul_div_assoc,eq_div_iff (Nat.cast_ne_zero.mpr hl.ne')]
    norm_cast
    rw [mul_right_comm,Nat.div_mul_cancel hd]
  refine ⟨?_,he⟩
  have hn := IsUltrametricDist.norm_natCast_le_one ℂ_[p] ((Q-1)/l*a)
  rwa [he,norm_mul,unit W h,one_mul] at hn

lemma order (Q l : ℕ) (hq : Q > 1) (hl : l ∣ Q-1) (n : ℕ) :
    (Q^n-1) = l * Family.turns Q ((Q-1)/l) n := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Q-1 by omega)
  rw [mul_left_comm _ l,Family.turns_closed,mul_comm l,mul_assoc,mul_comm ((Q-1)/l),
    Nat.mul_div_cancel' hl,mul_comm]

lemma average {x : ℂ_[p]} (h : x^l = 1) :
    ∑ j ∈ Ico 1 l, x^j = (if x=1 then (l:ℂ_[p]) else 0) - 1 ∨ l=0 := by
  by_cases hl : l=0
  · exact Or.inr hl
  left
  rw [sum_Ico_eq_sub _ (by omega : 1 ≤ l),sum_range_one,pow_zero]
  split
  · next hx => simp [hx]
  next hx =>
    rw [geom_sum_eq hx,h,sub_self,zero_div]
end Avoid
end GammaProg.Joint
end
end

/- Arrive -/
section
noncomputable section
namespace GpFruit.Stage
open Finset Equiv GammaDwork GammaProg GammaProg.Mahler Silent.Tate Digits
open GammaProg.Joint GammaProg.Poles
open scoped Classical
variable {p n d k : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
variable {φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]} {z : ℂ_[p]}

abbrev massless (A B : Type) [Fintype B] (t : ℕ) : Tiles A B t → PosReal :=
  fun _ => PosReal.one

omit [Fintype A] [DecidableEq B] in
lemma along_norm (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype B] (t : ℕ) :
    ‖along p A B t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [along,sum_apply,one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun i _ => ?_
  have hn : ‖(mulVar i : Maps p A B t t)‖ ≤ 1 := WeightedC0.norm_mkCLM_le _ _ _ _
  simpa only [one_mul] using (mulVar i).le_of_opNorm_le hn x

variable [LinearOrder (Option B)] [NeZero n]
variable (hp : 2 ≤ p)
abbrev Inputs (B : Type) [Fintype B] (p n : ℕ) :=
  Darts (p^n) (∅ : Finset (Option B))

def ensemble (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (h : Move S S n 1) :
    Family p (massless A B 0) (Inputs B p n) where
  ex a := ∑ i, Grid.digits a.val i
  op := piece hp A hb h
  nu a := by
    unfold piece
    apply IsNuclear.smul
    exact (trace_formula (Drift.allRows_var A _ _) (power_contract p n)
      (Drift.cartier p 1 (p^n) (Grid.digits a.val)).hd).1

lemma piece_move (hb : 1 ≤ Fintype.card B) (h : Move S S n 1)
    (a : Inputs B p n) (i : Option B) (x : Sheet p A B 0) :
    piece hp A hb h a (mulVar i x) =
    digit (mulVar i) (p^n) (Grid.digits a.val i) (piece hp A hb h a x) := by
  unfold piece
  have he := Drift.allRows_var A (Drift.cartier p 1 (p^n) (Grid.digits a.val))
    (selected hp hb h (available (card_empty (α:=Option B))) card_empty a).base i x
  rw [smul_apply,he,smul_add]
  simp only [digit,add_apply,smul_apply,one_apply_eq_self,Drift.cartier,Perm.one_apply,map_smul]
  module

theorem covariant (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (h : Move S S n 1) :
    (ensemble hp A hb h).Covariant (p^n) (along p A B 0) := by
  refine ⟨along_norm _ _ _ _,fun a => (short_piece hp hb h a none).short,fun a x => ?_⟩
  change piece hp A hb h a (along p A B 0 x) =
    digit (along p A B 0) (p^n) (∑ i, Grid.digits a.val i) (piece hp A hb h a x)
  simp only [along,sum_apply,map_sum,piece_move,digit,add_apply,smul_apply,one_apply_eq_self,
    Nat.cast_sum,sum_add_distrib,Finset.smul_sum,Finset.sum_smul]

theorem Witness.at_one (H : Witness e hb S S.scalar φ) (hs : Move S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) :
    (ensemble hp A hb hs).Eigen φ z := by
  intro x
  have hk (y : Sheet p A B 0) : φ (trim p A B 0 y) = φ y :=
    sub_eq_zero.mp ((map_sub φ _ _).symm.trans (H.1 _ (by rw [map_sub,project_trim,sub_self])))
  rw [← he,transfer_eq A hp hb hs card_empty]
  simp only [Family.atPoint,ensemble,one_pow,one_smul,blend,sum_apply,smul_apply,map_sum,piece,
    map_smul,branch,fanout,ContinuousLinearMap.comp_apply,hk]
  exact sum_congr Orbit.agree (fun _ _ => rfl)

variable {C : Type} {W : Window p C} {c : C} {y : ℂ_[p]}
  {L : Joint.Dual p (cross W.w (massless A B 0))}

open Family

omit [LinearOrder (Option B)] [NeZero n] [DecidableEq B] in
lemma keeps_project (i : ℕ) (x : Sheet p A B 0) (hx : project e p B 0 x = 0) :
    project e p B 0 (Mahler.weight (Family.offset (along p A B 0) y) i x) = 0 := by
  have hm (k : ℕ) : project e p B 0 (Gauge.fall (Family.offset (along p A B 0) y) k x) = 0 := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Gauge.fall_succ,map_sub,map_smul,ih,smul_zero,sub_zero]
      generalize Gauge.fall (Family.offset (along p A B 0) y) k x = v at ih ⊢
      simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,ih,smul_zero,
        sub_zero,along,sum_apply,map_sum]
      exact sum_eq_zero fun j _ => var_project e j _ ih
  rw [Mahler.weight,smul_apply,map_smul,hm,smul_zero]

omit [LinearOrder (Option B)] [NeZero n] in
lemma Witness.kill_project (H : Witness e hb S S.scalar φ)
    (hL : Residue W c (Family.offset (along p A B 0) y) φ L) (x : Sheet p A B 0)
    (hx : project e p B 0 x = 0) (v : W.Space) :
    L (Joint.pair v x) = 0 := by
  have ht : L.comp (left x) = 0 := by
    apply by_atoms
    rintro ⟨a,i⟩
    change L (Joint.pair (W.point a i) x) = 0
    rw [hL.value,H.1 _ (keeps_project _ _ hx),ite_self]
  exact DFunLike.congr_fun ht v

omit [LinearOrder (Option B)] [NeZero n] in
lemma Witness.kill_edge (H : Witness e hb S S.scalar φ)
    (hL : Residue W c (Family.offset (along p A B 0) y) φ L) (i : Option B) :
    L.comp (kron (1:W.Endo) (startM A hb S (some i))) =
      L.comp (kron W.shift (S.scalar i • startM A hb S none)) := by
  refine hL.active_edge (Y:=Family.offset (along p A B 1) y) ?_ ?_ ?_
  · intro x
    simp only [Family.offset,sub_apply,along_move,reduceCtorEq,ite_false,map_sub,map_smul,
      smul_apply,one_apply_eq_self]
    abel
  · intro x
    simp only [Family.offset,sub_apply,smul_apply,map_smul,along_move,ite_true,add_zero,
      map_sub,one_apply_eq_self]
    module
  · intro x
    rw [smul_apply,map_smul]
    exact H.2 i x

def GlobalWitness (W : Window p C) (h : Move S S n 1) (e : A ≃ Fin d ⊕ Fin k)
    (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) (a : ℕ) (z : ℂ_[p]) (L : Joint.Dual p
      (cross W.w (massless A B 0))) :=
  L ≠ 0 ∧ L.comp (((ensemble hp A hb h).twist a).global W (p^n)) = z • L ∧
  (∀ x : Sheet p A B 0, project e p B 0 x = 0 → ∀ v : W.Space, L (Joint.pair v x) = 0) ∧
  ∀ i : Option B, L.comp (kron (1:W.Endo) (startM A hb S (some i))) =
    L.comp (kron W.shift (S.scalar i • startM A hb S none))

theorem Witness.arrive (H : Witness e hb S S.scalar φ) (hs : Move S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x)
    (hf : φ ≠ 0) (hz : z ≠ 0) (hc : W.z c = 1) (hq : W.Size (p^n))
    {l : ℕ} (hl : 0 < l) (hd : l ∣ p^n-1) (a : ℕ) :
    ∃ L, GlobalWitness W hs e hp hb ((p^n-1)/l*a) z L ∧
      L.comp (joint W.H (Family.offset (along p A B 0) ((a:ℂ_[p])/l))) = 0 := by
  obtain ⟨hy,ha⟩ := Avoid.realize W hq hl hd a
  have h₁ := (covariant hp A hb hs).twist hy ha
  have h₂ := (H.at_one hp hs he).twist ((p^n-1)/l*a)
  obtain ⟨L,hL⟩ := h₁.lift h₂ hz (NeZero.pos n) hc
  exact ⟨L,⟨hL.nonzero hf,hL.eigen h₁ h₂,H.kill_project hL,H.kill_edge hL⟩,hL.horizontal⟩
end GpFruit.Stage
end
end
