import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Specialize

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open NumberField Filter Topology
namespace Adic

open MvPolynomial
variable {α H : Type} [Field H]
abbrev Form (α : Type) := MvPolynomial α ℤ
def run (x : α → H) := eval₂Hom (Int.castRingHom H) x

lemma run_X (x : α → H) (a : α) : run x (X a) = x a := by simp [run]
lemma run_C (x : α → H) (z : ℤ) : run x (MvPolynomial.C z) = z := by simp [run]

def Close (n x y : H) := IsIntegral ℤ ((x-y)/n)

lemma Close.fixed (n x : H) : Close n x x := by simp [Close,isIntegral_zero]
lemma Close.add {n x y z w : H} (h : Close n x y) (g : Close n z w) :
    Close n (x+z) (y+w) := by
  unfold Close
  rw [add_sub_add_comm,add_div];exact IsIntegral.add h g

lemma Close.mul {n x y z w : H} (h : Close n x y) (g : Close n z w)
    (a : IsIntegral ℤ x) (b : IsIntegral ℤ w) : Close n (x*z) (y*w) := by
  unfold Close
  rw [show (x*z-y*w)/n = x*((z-w)/n)+((x-y)/n)*w by ring]
  exact (a.mul g).add (IsIntegral.mul h b)

lemma Close.scale {n x y z : H} (h : Close n x y) (a : IsIntegral ℤ z) :
    Close n (z*x) (z*y) := by
  unfold Close
  rw [← mul_sub,mul_div_assoc]
  exact a.mul h

def Good (P : Form α) (e : ℕ) :=
  ∀ {F : Type} [Field F] (n d : F), IsIntegral ℤ d →
    ∀ x y : α → F, (∀ i, IsIntegral ℤ (d*x i)) → (∀ i, IsIntegral ℤ (d*y i)) →
      (∀ i, Close n (x i) (y i)) →
      IsIntegral ℤ (d^e*run x P) ∧ Close n (d^e*run x P) (d^e*run y P)

lemma Good.raise {P : Form α} {e : ℕ} (h : Good P e) (r : ℕ) : Good P (r+e) := by
  intro F _ n d hd x y hx hy hxy
  obtain ⟨a,b⟩ := h n d hd x y hx hy hxy
  rw [pow_add,mul_assoc,mul_assoc]
  exact ⟨(hd.pow _).mul a,b.scale (hd.pow _)⟩

lemma scale_exists (P : Form α) : ∃ e, Good P e := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,?_⟩
    intro F _ n d hd x y hx hy hxy
    rw [run_C,run_C,pow_zero,one_mul]
    exact ⟨isIntegral_intCast _,Close.fixed _ _⟩
  | add P Q f g =>
    obtain ⟨a,ha⟩ := f
    obtain ⟨b,hb⟩ := g
    have ha' : Good P (b+a) := ha.raise b
    rw [add_comm] at ha'
    refine ⟨a+b,?_⟩
    intro F _ n d hd x y hx hy hxy
    obtain ⟨h,k⟩ := ha' n d hd x y hx hy hxy
    obtain ⟨u,v⟩ := hb.raise a n d hd x y hx hy hxy
    rw [map_add,map_add,mul_add,mul_add]
    exact ⟨h.add u,k.add v⟩
  | mul_X P i f =>
    obtain ⟨e,he⟩ := f
    refine ⟨e+1,?_⟩
    intro F _ n d hd x y hx hy hxy
    obtain ⟨h,k⟩ := he n d hd x y hx hy hxy
    rw [map_mul,map_mul,run_X,run_X,pow_succ,mul_mul_mul_comm (d^e) d,
      mul_mul_mul_comm (d^e) d]
    exact ⟨h.mul (hx i),k.mul ((hxy i).scale hd) h (hy i)⟩

def deg (P : Form α) := (scale_exists P).choose
def Test (P : Form α) (d : ℕ) (r : ℕ) (x : α → H) :=
    IsIntegral ℤ ((d:H)^deg P*run x P / (modulus r:H))

lemma test_of_exact (P : Form α) (d r : ℕ) (x y : α → H)
    (hx : ∀ i, IsIntegral ℤ ((d:H)*x i)) (hy : ∀ i, IsIntegral ℤ ((d:H)*y i))
    (hc : ∀ i, Close (modulus r:H) (x i) (y i)) (hz : run y P = 0) : Test P d r x := by
  have t := ((scale_exists P).choose_spec (modulus r:H) (d:H) (isIntegral_natCast d) x y hx hy hc).2
  simpa only [Test,deg,Close,hz,mul_zero,sub_zero] using t

variable {p : ℕ} [Fact p.Prime] {W : Type} [Field W]
variable {i : H →+* W} {j : ℚ_[p] →+* W}

lemma lim_run (P : Form α) {x : ℕ → α → H} {y : α → W}
    (h : ∀ a, Lim i j (fun r => x r a) (y a)) :
    Lim i j (fun r => run (x r) P) (run y P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simpa [run_C] using (Lim.constant (i:=i) (j:=j) (z:H))
  | add f g a b => simpa only [map_add] using a.plus b
  | mul_X f a b => simp only [map_mul,run_X];exact b.mul (h a)

lemma exact_of_test [NumberField H] [CharZero W] (P : Form α) {d : ℕ} (hd : d ≠ 0)
    {x : ℕ → α → H} {y : α → W} (h : ∀ a, Lim i j (fun r => x r a) (y a))
    (ht : ∀ᶠ r in u, Test P d r (x r)) : run y P = 0 := by
  have hv := ((Lim.constant ((d:H)^deg P)).mul (lim_run P h)).vanish ht
  rw [map_pow,map_natCast] at hv
  exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (by exact_mod_cast hd))
end Adic

end
end PRank
