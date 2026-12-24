import Conjectures.Goldbach.DswStepGammaProgression.Terminal

noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word

variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}
  {κ z : ℂ_[p]} {φ : Dual p w} {θ : Dual p v}

namespace Frame
variable {k n b l j : ℕ}

lemma tensor (s : F.Prepared) (m : F.Morph Q X.atPoint) (k : X.Covariant Q F.Y)
    (f : F.TestAt φ) (he : X.Eigen φ z) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (J : Type) (v : J → PosReal) (C : Type) (_ : Fintype C) (E : Frame p v)
      (Y : Family p v C) (θ : Dual p v),
      E.Prepared ∧ E.Morph Q Y.atPoint ∧ Y.Covariant Q E.Y ∧
      E.TestAt θ ∧ Y.Eigen θ (z^r) ∧ ∀ (x : ℂ_[p]) (n : ℕ), 0 < n →
        signed E Y Q n x = signed F X Q n x ^ r := by
  induction r,hr using Nat.le_induction with
  | base =>
    refine ⟨I,w,A,inferInstance,F,X,φ,s,m,k,f,?_,fun x n _ => (pow_one _).symm⟩
    rwa [pow_one]
  | succ r hr ih =>
    obtain ⟨J,v,C,hC,E,Y,θ,hs,hm,hk,hf,hg,ht⟩ := ih
    obtain ⟨ρ,hρ⟩ := dual_pair θ φ
    refine ⟨J × I,cross v w,C × A,inferInstance,E.product F,Y.pairWith X,ρ,hs.prod s,
      hm.tensor m,hk.product k,hf.tensor f hρ,?_,fun x n hn => ?_⟩
    · have hv : ρ.comp ((Y.pairWith X).atPoint 1) = (z^(r+1)) • ρ := by
        apply by_pairs
        intro x y
        rw [ContinuousLinearMap.comp_apply,Family.at_pair,act,hρ,hg,he,smul_apply,hρ,smul_eq_mul,
          pow_succ]
        ring
      exact fun x => DFunLike.congr_fun hv x
    rw [signed_mul _ _ _ _ hn,ht x n hn,pow_succ]

lemma Morph.stack {M : ℕ} {Y : Family p w C}
    (m : F.Morph Q X.atPoint) (h : F.Morph M Y.atPoint) :
    F.Morph (Q*M) (X.stack Y Q).atPoint where
  edge a y := by
    rw [Family.at_stack,mul_apply_eq_comp,mul_apply_eq_comp,m.edge,pow_mul,← teichLift_pow,h.edge]
  sign a y := by
    rw [Family.at_stack,mul_apply_eq_comp,mul_apply_eq_comp,m.sign,← teichLift_pow,h.sign]
  proj a y := by
    rw [Family.at_stack,mul_apply_eq_comp,mul_apply_eq_comp,m.proj,← teichLift_pow,h.proj]

lemma enlarge (m : F.Morph Q X.atPoint) (h : X.Covariant Q F.Y) (he : X.Eigen φ z)
    (hk : 1 ≤ k) : ∃ (C : Type) (_ : Fintype C) (Y : Family p w C),
      F.Morph (Q^k) Y.atPoint ∧ Y.Covariant (Q^k) F.Y ∧ Y.Eigen φ (z^k) ∧
      ∀ x, Y.atPoint x = X.sampled Q x k := by
  induction k,hk using Nat.le_induction with
  | base =>
    refine ⟨A,inferInstance,X,?_,?_,?_,fun x => ?_⟩
    · rwa [pow_one]
    · rwa [pow_one]
    · rwa [pow_one]
    rw [Family.sampled,Family.sampled,pow_zero,pow_one,mul_one]
  | succ k hk ih =>
    obtain ⟨C,hC,Y,hm,hh,hz,ht⟩ := ih
    refine ⟨C × A,inferInstance,Y.stack X (Q^k),by rw [pow_succ];exact hm.stack m,
      by rw [pow_succ];exact hh.stack h,fun x => ?_,fun x => ?_⟩
    · rw [Family.at_stack,one_pow,mul_apply_eq_comp,he,hz,pow_succ',mul_assoc]
    rw [Family.at_stack,ht,Family.sampled]

lemma sample_add (X : Family p w A) (x : ℂ_[p]) (Q k n : ℕ) :
    X.sampled Q x (k+n) = X.sampled Q (x^(Q^k)) n * X.sampled Q x k := by
  induction n with
  | zero => rw [Nat.add_zero,Family.sampled,one_mul]
  | succ n ih =>
    rw [← Nat.add_assoc,Family.sampled,ih,Family.sampled,
      pow_add,← pow_mul,mul_assoc]

lemma sample_power {Y : Family p w C} (h : ∀ x, Y.atPoint x = X.sampled Q x k) (n : ℕ) (x : ℂ_[p]) :
    Y.sampled (Q^k) x n = X.sampled Q x (k*n) := by
  induction n with
  | zero => rw [Nat.mul_zero,Family.sampled,Family.sampled]
  | succ n ih =>
    rw [Family.sampled,h,ih,Nat.mul_succ,sample_add,← pow_mul]

def Safe (F : Frame p w) (l : ℕ) := ∀ a : ℕ, 0 < a → a < l → ∀ j : ℕ,
  ¬ F.action.HasEigenvalue ((a:ℂ_[p])/l-j)

lemma Prepared.prime (s : F.Prepared) :
    ∃ l : ℕ, p < l ∧ l.Prime ∧ F.Safe l := by
  have hf := s.base
  exact Avoid.many F.action.finite_hasEigenvalue p

lemma multiple (b : ℕ) (hb : 1 ≤ b) (hl : p < l) (hp : l.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ l ∣ p^(b*k)-1 := by
  let _ : Fact l.Prime := ⟨hp⟩
  have hpos := (Fact.out : p.Prime).pos
  have hu : (p:ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hpos hl
  refine ⟨l-1,by have := hp.two_le; omega,?_⟩
  have he : ((p:ZMod l)^(b*(l-1))) = 1 := by
    rw [mul_comm,pow_mul,ZMod.pow_card_sub_one_eq_one hu,one_pow]
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ hpos),Nat.cast_one,Nat.cast_pow,
    he,sub_self]

abbrev TwistSet (l : ℕ) := ↥(Ico 1 l)

def idx (Q l : ℕ) (a : TwistSet l) := (Q-1)/l * a.val

lemma twist_ok (L : W.Loop Q) (h : X.Covariant Q F.Y)
    (hl : 0 < l) (hd : l ∣ Q-1) (a : TwistSet l) :
    (X.twist (idx Q l a)).Covariant Q (Family.offset F.Y ((a.val:ℂ_[p])/l)) := by
  obtain ⟨hx,he⟩ := Avoid.realize (Window.Loop.dummy W) L.size hl hd a.val
  exact h.twist hx he

def Pass (F : Frame p w) (X : Family p w A) (Q l : ℕ) (z : ℂ_[p]) (W : Window p B) :=
  ∀ a : TwistSet l, F.Check (X.twist (idx Q l a)) W z⁻¹ ∧
    F.Check (X.twist (idx Q l a)) W ((Q:ℂ_[p])*z⁻¹)

lemma Prepared.approve (s : F.Prepared) (X : Family p w A) (Q l : ℕ) (z : ℂ_[p]) :
    Available fun f : Scene p => F.Pass X Q l z f.W :=
  Available.all _ fun a => (s.control (X.twist (idx Q l a)) z⁻¹).joint
    (s.control (X.twist (idx Q l a)) ((Q:ℂ_[p])*z⁻¹))

lemma Check.norm_eq {y : ℂ_[p]} (h : F.Check X W z) (he : ‖y‖ = ‖z‖) :
    F.Check X W y := by
  obtain ⟨P,ε,hε,hm,hg,hs⟩ := h.limit
  exact ⟨h.small,h.powers,P,ε,hε,by rw [norm_pow,he,← norm_pow];exact hm,hg,hs⟩

variable [Fintype B] (L : W.Loop (p^b))
    (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hd : l ∣ p^b-1)

def collection (L : W.Loop (p^b)) (m : F.Morph (p^b) X.atPoint) (h : X.Covariant (p^b) F.Y)
    (hl : l.Prime) (hd : l ∣ p^b-1) (a : TwistSet l) :=
  wheel L (m.twist (idx (p^b) l a)) (twist_ok L h hl.pos hd a)

lemma collection_test (hs : W.Separated) (hp : F.Pass X (p^b) l z W) (hz : z ≠ 0)
    (ha : F.Safe l) (a : TwistSet l) (y : ℂ_[p]) (hy : ‖y‖ = ‖z⁻¹‖) :
    (collection L m h hl hd a).Vacant y ∧
    (collection L m h hl hd a).Faithful (((p^b:ℕ):ℂ_[p])*y) := by
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr (inv_ne_zero hz)))
  have hq : ((p^b:ℕ):ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact ⟨vacant L _ _ hs ((hp a).1.norm_eq hy) hn,
    faithful L _ _ hs ((hp a).2.norm_eq (by rw [norm_mul,norm_mul,hy])) (mul_ne_zero hq hn)
      (ha a.val (mem_Ico.mp a.property).1 (mem_Ico.mp a.property).2)⟩

lemma collection_hit (hs : W.Separated) (hi : Function.Injective L.f) {c : B} (hc : W.z c = 1)
    (hb : 0 < b) (hf : F.TestAt φ) (he : X.Eigen φ z) (hz : z ≠ 0) (a : TwistSet l) :
    ∃ ψ, (collection L m h hl hd a).Detect z⁻¹ ψ := by
  have hk := twist_ok L h hl.pos hd a
  obtain ⟨ψ,hr⟩ := hk.lift (he.twist _) hz hb hc
  exact ⟨ψ,detects L hs hi _ hk hf hr (he.twist _)⟩

def amp (F : Frame p w) (X : Family p w A) (Q l n : ℕ) (x : ℂ_[p]) :=
  ∑ a : TwistSet l, signed F (X.twist (idx Q l a)) Q n x

lemma amp_eval (F : Frame p w) (X : Family p w A) (hq : 1 < Q) (hl : l.Prime)
    (hd : l ∣ Q-1) {x : ℂ_[p]} (hx : x^(Q^n-1) = 1) :
    amp F X Q l n x =
      ((if x^((Q^n-1)/l) = 1 then (l:ℂ_[p]) else 0)-1) * signed F X Q n x := by
  have he := Avoid.order Q l hq hd n
  have hv : (Q^n-1)/l = Family.turns Q ((Q-1)/l) n := by
    rw [he,Nat.mul_div_cancel_left _ hl.pos]
  have hh : (x^((Q^n-1)/l))^l = 1 := by
    rw [← pow_mul,Nat.div_mul_cancel (show l ∣ Q^n-1 from ⟨_,he⟩),hx]
  rw [amp,← (Avoid.average hh).resolve_right hl.ne_zero,sum_mul,← Finset.sum_attach (Ico 1 l)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ht : Family.turns Q (idx Q l a) n = (Q^n-1)/l*a.val := by
    simp only [idx,hv,Family.turns,Finset.sum_mul,mul_assoc]
  rw [signed_twist,ht,pow_mul]
