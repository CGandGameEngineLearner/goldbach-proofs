import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Mirror

namespace GlobalEis
open Function
open scoped Classical
noncomputable section
variable {G I : Type} {h : G → ℤ} {lift : I → G → G} {tw : Family G}
  {Q : Polynomial ℂ} {f : G → ℂ} {S : Finset ℤ} {v : ℤ → G → ℂ}
  {T : ℂ → ℂ} {w : G → ℂ} {J : G → Type} {move : ∀ g, J g → G}

def pulse (b : ℤ) (a : ℂ) (n : ℤ) := if n = b then a else 0

lemma pulse_sum (b : ℤ) (a z : ℂ) : HasSum (fun n => pulse b a n * z^n) (a * z^b) := by
  apply (hasSum_ite_eq b (a * z^b)).congr_fun
  intro i
  by_cases h : i = b <;> simp [pulse,h]

def boundary (Q : Polynomial ℂ) (h : G → ℤ) (lift : I → G → G) (tw : Family G)
    (w : G → ℂ) (move : ∀ g, J g → G) (f : G → ℂ) (S : Finset ℤ) (v : ℤ → G → ℂ) :=
  ∀ x n, mean (fun j => defect Q h lift tw f (move x j) n) =
    convolve Q (pulse (h x) (w x * f x)) n +
    ∑ i ∈ S, pulse (i-h x) (w x * v i x) n

def packetValue (Q : Polynomial ℂ) (S : Finset ℤ) (v : ℤ → G → ℂ) (z : ℂ) :=
  ∑ i ∈ S, (z^i / Q.eval z) • v i

lemma mean_fourier {X : Type} (u : X → ℤ → ℂ) (hu : ∀ i, HasFiniteSupport (u i))
    (z a : ℂ) (ha : a ≠ 0) : HasSum (fun n => mean (fun i => u i n) * z^n)
      (a * mean (fun i => fourier (u i) z / a)) := by
  cases finite_or_infinite X with
  | inr hinf =>
    simp [mean,Nat.card_eq_zero_of_infinite,hasSum_zero]
  | inl fin =>
    let _ := Fintype.ofFinite X
    have e := (hasSum_sum (s := Finset.univ) (fun i _ => fourier_sum (hu i) z)).mul_left
      (Nat.card X : ℂ)⁻¹
    simp only [mean,tsum_fintype,mul_assoc,mul_left_comm a]
    rw [Finset.mul_sum]
    simp only [mul_div_cancel₀ _ ha]
    simpa only [← Finset.sum_mul] using e

lemma boundary.value (e : boundary Q h lift tw w move f S v)
    (rf : regular Q h lift tw f) (hw : ∀ x, w x ≠ 0)
    {s : ℂ} (hz : T s ≠ 0) (hq : Q.eval (T s) ≠ 0) :
    recover T h move w (continued T Q h lift tw) f s = packetValue Q S v (T s) := by
  funext x
  have eq := mean_fourier (fun j => defect Q h lift tw f (move x j))
    (fun j => rf _) (T s) (Q.eval (T s)) hq
  have en := (times_denominator Q hz (pulse_sum (h x) (w x * f x) (T s))).add
    (hasSum_sum (s := S) (fun i _ => pulse_sum (i-h x) (w x * v i x) (T s)))
  have he : Q.eval (T s) * mean (fun j => continued T Q h lift tw f s (move x j)) =
      Q.eval (T s) * (w x * f x * T s ^ h x) +
        ∑ i ∈ S, w x * v i x * T s ^ (i-h x) := by
    simp only [continued,ite_eq_right hq]
    apply eq.unique
    apply en.congr_fun
    intro n
    rw [e x n,add_mul,Finset.sum_mul]
  rw [recover,← mul_right_inj' (hw x),mul_inv_cancel_left₀ (hw x),← mul_right_inj' hq,
      mul_left_comm (Q.eval (T s)),mul_sub,he]
  simp only [packetValue,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (w x * f x),add_sub_cancel_left,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [zpow_sub₀ hz]
  have := zpow_ne_zero (h x) hz
  field_simp

end
end GlobalEis