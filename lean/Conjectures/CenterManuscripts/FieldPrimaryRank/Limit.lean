import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldSelmerFinite

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open NumberField Filter Topology
namespace Adic

abbrev U := Ultrafilter.of (atTop : Filter ℕ)
abbrev u := U.toFilter
def modulus (n : ℕ) := n.factorial ^ (n+1)
lemma mod_pos (n : ℕ) : 0 < modulus n := pow_pos (Nat.factorial_pos n) _

variable {p : ℕ} [hp : Fact p.Prime]

lemma tends_zero : Tendsto (fun n => (modulus n:ℚ_[p])) u (𝓝 0) := by
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply squeeze_zero_norm' _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg (p:ℚ_[p])) Padic.norm_p_lt_one)
  filter_upwards [eventually_ge_atTop p] with n hn
  obtain ⟨c,hc⟩ : p^n ∣ modulus n :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.out.pos hn) n).trans (pow_dvd_pow _ (by omega))
  rw [hc,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
  apply mul_le_of_le_one_right (by positivity)
  simpa using (Padic.norm_int_le_one (p:=p) (c:ℤ))

lemma has_lim (z : ℕ → ℤ) : ∃ a : ℚ_[p], Tendsto (fun n => (z n : ℚ_[p])) u (𝓝 a) := by
  let f := fun n => (z n : ℚ_[p])
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:ℚ_[p]) 1).ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ n in u, f n ∈ Metric.closedBall 0 1 from
      Eventually.of_forall fun n => by simpa [Metric.mem_closedBall,f] using
        (Padic.norm_int_le_one (p:=p) (z n)))
  exact ⟨a,ha⟩

variable {H W : Type} [Field H] [Field W] (i : H →+* W) (j : ℚ_[p] →+* W)

/-- Extend a p-adic limit across the finitely many coordinates of an algebraic field. -/
inductive Lim : (ℕ → H) → W → Prop where
  | term (z : ℕ → ℤ) {a : ℚ_[p]} (ha : Tendsto (fun n => (z n:ℚ_[p])) u (𝓝 a)) (b : H) :
      Lim (fun n => (z n:H)*b) (j a * i b)
  | plus {f g x y} : Lim f x → Lim g y → Lim (fun n => f n + g n) (x+y)

namespace Lim
variable {i j} {f g : ℕ → H} {x y : W}

theorem mul (hf : Lim i j f x) (hg : Lim i j g y) :
    Lim i j (fun n => f n * g n) (x*y) := by
  induction hf with
  | plus _ _ h1 h2 => simp only [add_mul]; exact h1.plus h2
  | @term z a h b =>
    induction hg with
    | plus _ _ h1 h2 => simp only [mul_add]; exact h1.plus h2
    | @term t a' ht c =>
      have l := Lim.term (i:=i) (j:=j) (fun n => z n*t n) (a:=a*a') (by simpa using h.mul ht) (b*c)
      simp only [Int.cast_mul,map_mul] at l
      convert l using 1
      · funext n;ring
      · ring

lemma constant (b : H) : Lim i j (fun _ => b) (i b) := by
  simpa using Lim.term (i:=i) (j:=j) (fun _ => 1) tendsto_const_nhds b
lemma zero : Lim i j (fun _ => 0) 0 := by simpa using (constant (i:=i) (j:=j) 0)
lemma neg (h : Lim i j f x) : Lim i j (fun n => -f n) (-x) := by
  simpa using (constant (-1)).mul h
lemma sub (h : Lim i j f x) (k : Lim i j g y) : Lim i j (fun n => f n-g n) (x-y) := by
  simpa only [sub_eq_add_neg] using h.plus k.neg
lemma pow (h : Lim i j f x) (r : ℕ) : Lim i j (fun n => f n ^ r) (x^r) := by
  induction r with
  | zero => simpa using (constant (i:=i) (j:=j) 1)
  | succ r ih => simpa only [pow_succ] using ih.mul h

lemma sum {ι : Type} (s : Finset ι) (F : ι → ℕ → H) (X : ι → W)
    (h : ∀ a, Lim i j (F a) (X a)) :
    Lim i j (fun n => ∑ a ∈ s, F a n) (∑ a ∈ s, X a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact zero
  | @insert a s ha ih => simp only [Finset.sum_insert ha];exact (h a).plus ih

end Lim
end Adic

end
end PRank
