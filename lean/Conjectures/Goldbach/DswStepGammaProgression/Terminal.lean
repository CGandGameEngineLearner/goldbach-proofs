import Conjectures.Goldbach.DswStepGammaProgression.Poles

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

namespace Wheel
variable {q : ℂ_[p]} (U : Wheel p w q)

lemma raw_eq (n : ℕ) (hn : 1 ≤ n) :
    U.raw n = (q^n-1) * nuclearTrace (U.G * U.R * U.T^n) := by
  have he : U.cut false - U.cut true = U.G * U.R := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sub_apply,cut_val,cut_val,mul_apply_eq_comp]
    simp only [sign,ite_true,Bool.false_eq_true,ite_false,one_smul,neg_smul]
    module
  have hh (b : Bool) : (U.face b).op ^ n = U.cut b * U.T^n := Projected.pow (A:=U.slice b) hn
  rw [raw,Block.trace,Block.trace,hh,hh,← he,sub_mul (U.cut false)]
  exact congrArg ((q^n-1)* ·) (nuclearTrace_sub
    ((U.nuc.pow hn).comp_left (U.cut false)) ((U.nuc.pow hn).comp_left (U.cut true))).symm
end Wheel

variable (X)

def finalMap (D : Endo p w) : Family p w A where
  ex := X.ex
  op i := D * X.op i
  nu i := (X.nu i).comp_left _

lemma finalPoint (D : Endo p w) (a : ℂ_[p]) :
    (finalMap X D).atPoint a = D * X.atPoint a := by
  simp only [finalMap,Family.atPoint,Finset.mul_sum,mul_smul_comm]

lemma finalGlobal (D : Endo p w) (W : Window p B) :
    (finalMap X D).global W Q = up W D * X.global W Q := by
  simp only [finalMap,Family.global,up,Finset.mul_sum,Joint.mul,one_mul]

variable [Fintype B] (L : W.Loop Q) {n : ℕ}
lemma finalTrace {K : Type} [Fintype K] (D : Endo p w)
    (hn : 0 < n) (hf : ∀ b, (L.f^[n]) b = b) (h : W.Size (Q^n)) (f : K → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (((Q^n:ℕ):ℂ_[p])-1) * nuclearTrace (up W D * L.lap X ^ n) =
      ∑ x, nuclearTrace (D * X.sampled Q (f x) n) -
      ∑ b, nuclearTrace (D * X.sampled Q (W.z b) n) := by
  obtain ⟨M,hM,G,hg,ht⟩ := L.expand X hn
  rw [L.rep n hn hf] at hg
  change G.global W (Q^n) = _ at hg
  simpa only [finalGlobal,finalPoint,ht,hg] using (finalMap G D).measure W h f orth

def signed (F : Frame p w) (X : Family p w A) (Q : ℕ) (n : ℕ) (a : ℂ_[p]) :=
  nuclearTrace (F.G * F.R * X.sampled Q a n)

variable {X}

theorem raw_trace {K : Type} [Fintype K] (m : F.Morph Q X.atPoint)
    (k : X.Covariant Q (Family.offset F.Y κ)) (hn : 0 < n) (hf : ∀ b, (L.f^[n]) b = b)
    (h : W.Size (Q^n)) (f : K → ℂ_[p])
    (orth : ∀ a : ℕ, ∑ x, f x ^ a = if Q^n-1 ∣ a then ((Q^n:ℕ):ℂ_[p])-1 else 0) :
    (Frame.wheel L m k).raw n = ∑ x, signed F X Q n (f x) - ∑ b, signed F X Q n (W.z b) := by
  rw [Wheel.raw_eq _ n hn]
  have hh := finalTrace X L (F.G * F.R) hn hf h f orth
  rw [Nat.cast_pow] at hh
  change ((Q:ℂ_[p])^n-1) * nuclearTrace (up W F.G * up W F.R * L.lap X ^ n) = _
  have he : up W F.G * up W F.R = up W (F.G * F.R) := by rw [up,up,Joint.mul,one_mul];rfl
  rw [he]
  exact hh

lemma signed_twist (F : Frame p w) (X : Family p w A) (Q n r : ℕ) (x : ℂ_[p]) :
    signed F (X.twist r) Q n x = x ^ Family.turns Q r n * signed F X Q n x := by
  rw [signed,signed,Family.twist_sampled,mul_smul_comm,nuclearTrace_smul]

lemma signed_mul (F : Frame p w) (E : Frame p v) (Q n : ℕ) (hn : 1 ≤ n)
    (X : Family p w A) (Y : Family p v C) (x : ℂ_[p]) :
    signed (F.product E) (X.pairWith Y) Q n x = signed F X Q n x * signed E Y Q n x := by
  change nuclearTrace (kron F.G E.G * kron F.R E.R * (X.pairWith Y).sampled Q x n) = _
  rw [Family.sampled_pair,Joint.mul,Joint.mul]
  exact Joint.trace ((X.sampled_nuclear Q x hn).comp_left _) ((Y.sampled_nuclear Q x hn).comp_left _)
