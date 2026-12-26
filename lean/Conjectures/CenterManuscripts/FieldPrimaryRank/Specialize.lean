import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Limit

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open NumberField Filter Topology
namespace Adic

variable {p : ℕ} [Fact p.Prime]
variable {H W : Type} [Field H] [NumberField H] [Field W] [CharZero W]
variable (i : H →+* W) (j : ℚ_[p] →+* W)

def termwise (f : ℕ → H) := ∀ n, IsIntegral ℤ (f n)
lemma lift_int {f : ℕ → H} (h : termwise f) : ∃ w, Lim i j f w := by
  let a : ℕ → 𝓞 H := fun n => ⟨f n,h n⟩
  let b := RingOfIntegers.basis H
  let z := fun k n => b.repr (a n) k
  choose x hx using fun k => has_lim (p:=p) (z k)
  have t := Lim.sum Finset.univ _ _ (fun k =>
    Lim.term (i:=i) (j:=j) _ (hx k) ((b k):H))
  refine ⟨∑ k, j (x k) * i (b k),?_⟩
  convert t using 1
  funext n
  have u := congrArg (algebraMap (𝓞 H) H) (b.sum_repr (a n))
  simp only [map_sum,zsmul_eq_mul,map_mul,map_intCast] at u
  exact u.symm

variable {i j} {f g : ℕ → H} {x y : W}

lemma Lim.repr (h : Lim i j f x) :
    ∃ a : Module.Free.ChooseBasisIndex ℤ (𝓞 H) → ℚ_[p],
      (∀ k, Tendsto (fun n => ((integralBasis H).repr (f n) k : ℚ_[p])) u (𝓝 (a k))) ∧
      x = ∑ k, j (a k) * i (integralBasis H k) := by
  induction h with
  | @term z c hz b =>
    refine ⟨fun k => c * ((integralBasis H).repr b k:ℚ_[p]),fun k => ?_,?_⟩
    · have ht := hz.mul (tendsto_const_nhds (x:=((integralBasis H).repr b k:ℚ_[p])))
      apply ht.congr'
      filter_upwards with n
      rw [← zsmul_eq_mul b (z n),map_zsmul,Finsupp.smul_apply,zsmul_eq_mul,
        Rat.cast_mul,Rat.cast_intCast]
    · conv_lhs => rhs; rw [← (integralBasis H).sum_repr b]
      simp only [map_sum,Algebra.smul_def,map_mul,map_ratCast,show ∀ r : ℚ, i (algebraMap ℚ H r) = (r:W) from fun r => by simp,
        Finset.mul_sum,mul_assoc]
  | plus _ _ hf hg =>
    obtain ⟨a,ha,ea⟩ := hf
    obtain ⟨b,hb,eb⟩ := hg
    refine ⟨a+b,fun k => ?_,?_⟩
    · simpa only [map_add,Finsupp.add_apply,Rat.cast_add,Pi.add_apply] using (ha k).add (hb k)
    · simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,ea,eb]

lemma Lim.unique (hf : Lim i j f x) (hg : Lim i j g y) (he : f =ᶠ[u] g) : x=y := by
  obtain ⟨a,ha,ea⟩ := hf.repr
  obtain ⟨b,hb,eb⟩ := hg.repr
  have hab : a=b := by
    funext k
    apply tendsto_nhds_unique (ha k)
    exact (hb k).congr' (he.symm.mono fun n hn => by rw [hn])
  rw [ea,eb,hab]

lemma Lim.vanish (hf : Lim i j f x)
    (hz : ∀ᶠ n in u, IsIntegral ℤ (f n / (modulus n:H))) : x=0 := by
  let g : ℕ → H := fun n => if IsIntegral ℤ (f n / (modulus n:H)) then
    f n / (modulus n:H) else 0
  have hh : termwise g := by intro n; unfold g;split;assumption;exact isIntegral_zero
  obtain ⟨y,hy⟩ := lift_int i j hh
  have hm : Lim i j (fun n => (modulus n:H)) 0 := by
    simpa using (Lim.term (i:=i) (j:=j) (fun n => (modulus n:ℤ)) (a:=0)
      (by simpa using (tends_zero (p:=p))) 1)
  have h := hm.mul hy
  rw [zero_mul] at h
  apply hf.unique h
  filter_upwards [hz] with n hn
  simp only [g,if_pos hn]
  exact (mul_div_cancel₀ _ (by exact_mod_cast (mod_pos n).ne' : (modulus n:H) ≠ 0)).symm

lemma Lim.natural {i' : H →+* W} (h : Lim i j f x) (τ : W →+* W) (σ : H →+* H)
    (he : ∀ b, τ (i b) = i' (σ b)) (hj : ∀ a, τ (j a) = j a) :
    Lim i' j (fun n => σ (f n)) (τ x) := by
  induction h with
  | term z ha b =>
    simp only [map_mul,map_intCast,hj,he]
    exact Lim.term z ha (σ b)
  | plus _ _ h1 h2 => simp only [map_add];exact h1.plus h2

end Adic

end
end PRank
