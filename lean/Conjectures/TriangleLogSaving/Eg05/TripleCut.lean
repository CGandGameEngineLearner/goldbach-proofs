import Conjectures.TriangleLogSaving.Eg05.Uniform

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def Bdd (A : ℤ → ℤ → ℝ) := ∀ i j, |A i j| ≤ 1

lemma absorb_sq {ι : Type} {S : Finset ι} (hs : S.Nonempty) {a : ι → ℝ}
    (ha : ∀ i, |a i| ≤ 1) (b : ι → ℝ) :
    (𝔼 i ∈ S, a i * b i)^2 ≤ 𝔼 i ∈ S, b i^2 := by
  have h : (𝔼 i ∈ S, a i^2) ≤ 1 := expect_le hs fun i _ => by
    rw [←sq_abs,sq]; exact mul_le_one₀ (ha i) (abs_nonneg _) (ha i)
  exact (expect_mul_sq_le_sq_mul_sq S a b).trans
    (mul_le_of_le_one_left (expect_nonneg fun _ _ => sq_nonneg _) h)

lemma absorb_dup {ι κ : Type} {S : Finset ι} (hs : S.Nonempty) (T : Finset κ)
    {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) (F : ι → κ → ℝ) :
    (𝔼 i ∈ S, a i * 𝔼 j ∈ T, F i j)^2 ≤
      𝔼 r ∈ T, 𝔼 j ∈ T, 𝔼 i ∈ S, F i r * F i j := by
  apply (absorb_sq hs ha (fun i => 𝔼 j ∈ T, F i j)).trans_eq
  simp only [sq,expect_mul_expect]
  rw [expect_comm S T]
  exact expect_congr rfl fun _ _ => expect_comm S T _

lemma pairs {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb

def cut (M : ℕ) (u : ℤ) (f : ℤ → ℝ) (A B C : ℤ → ℤ → ℝ) :=
  𝔼 y ∈ sym M, 𝔼 z ∈ segment M,
    A y z * 𝔼 x ∈ sym M, B x z*C x y*f (u+x*y*z)

set_option maxHeartbeats 800000 in
theorem cut_bound {M : ℕ} (hm : 1 ≤ M) (u : ℤ) (f : ℤ → ℝ)
    {A B C : ℤ → ℤ → ℝ} (ha : Bdd A) (hb : Bdd B) (hc : Bdd C) :
    |cut M u f A B C|^8 ≤ oct M f u := by
  let F : ℤ → ℤ → ℤ → ℝ := fun x y z => B x z*C x y*f (u+x*y*z)
  let G : ℤ → ℤ → ℤ → ℤ → ℝ := fun r x z y =>
    C r y*C x y*f (u+r*y*z)*f (u+x*y*z)
  let D : ℤ → ℤ → ℤ → ℤ → ℝ := fun t y r x => C r t*C x t*C r y*C x y
  have h₁ : cut M u f A B C ^ 2 ≤
      𝔼 r ∈ sym M, 𝔼 x ∈ sym M, 𝔼 z ∈ segment M,
        B r z*B x z * 𝔼 y ∈ sym M, G r x z y := by
    have h := absorb_dup ((sym_ne (H:=M)).product (segment_ne hm)) (sym M)
      (fun p => ha p.1 p.2) (fun p x => F x p.1 p.2)
    simp only [expect_product] at h
    refine h.trans_eq (expect_congr rfl fun r _ => expect_congr rfl fun x _ => ?_)
    rw [expect_comm]
    refine expect_congr rfl fun z _ => ?_
    rw [mul_expect]
    exact expect_congr rfl fun y _ => by unfold F G; ring
  have h₂ : (cut M u f A B C ^ 2)^2 ≤
      𝔼 t ∈ sym M, 𝔼 y ∈ sym M, 𝔼 r ∈ sym M, 𝔼 x ∈ sym M,
        D t y r x * test M f (quad x y r t) u := by
    have h := absorb_dup ((sym_ne (H:=M)).product
      ((sym_ne (H:=M)).product (segment_ne hm))) (sym M)
      (fun p => pairs (hb p.1 p.2.2) (hb p.2.1 p.2.2))
      (fun p => G p.1 p.2.1 p.2.2)
    simp only [expect_product] at h
    refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans (h.trans_eq ?_)
    refine expect_congr rfl fun t _ => expect_congr rfl fun y _ =>
      expect_congr rfl fun r _ => expect_congr rfl fun x _ => ?_
    rw [test,mul_expect]
    exact expect_congr rfl fun z _ => by
      simp only [G,D,lines,Fin.prod_univ_four]
      change _ = _ * (f (u+x*y*z)*f (u+r*y*z)*f (u+x*t*z)*f (u+r*t*z))
      ring
  have hd (t y r x : ℤ) : |D t y r x| ≤ 1 :=
    pairs (pairs (pairs (hc _ _) (hc _ _)) (hc _ _)) (hc _ _)
  have h₃ := absorb_sq ((sym_ne (H:=M)).product ((sym_ne (H:=M)).product
      ((sym_ne (H:=M)).product (sym_ne (H:=M)))))
    (fun p => hd p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => test M f (quad p.2.2.2 p.2.1 p.2.2.1 p.1) u)
  simp only [expect_product] at h₃
  rw [show (8:ℕ) = 2*2*2 by decide,pow_mul,pow_mul,sq_abs]
  exact (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans
    (h₃.trans_eq (expect_congr rfl fun t _ => expect_comm _ _ _))

end EG05.Uniform
end
