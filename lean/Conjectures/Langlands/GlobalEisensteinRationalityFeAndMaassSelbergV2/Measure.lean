import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Build
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Orbits

namespace Unfold
open MulAction
open scoped Classical ComplexConjugate
noncomputable section
variable {Γ X : Type} [Group Γ] [MulAction Γ X]

lemma detect (hΓ : ∀ x : X, Finite (stabilizer Γ x)) {b : X → ℂ}
    (hb : ∀ r : Γ, ∀ x, b (r • x) = b x)
    (sm : Summable (fun q : orbitRel.Quotient Γ X => wt Γ q.out * b q.out * conj (b q.out)))
    (hz : integral Γ b b = 0) : b = 0 := by
  let f (q : orbitRel.Quotient Γ X) := (Nat.card (stabilizer Γ q.out) : ℝ)⁻¹ * ‖b q.out‖ ^ 2
  have hs : HasSum f 0 := by
    have t := Complex.hasSum_re (show HasSum _ (integral Γ b b) from sm.hasSum)
    rw [hz,Complex.zero_re] at t
    apply t.congr_fun
    intro q
    rw [mul_assoc,Complex.mul_conj',wt]
    simp only [f,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  funext x
  let q : orbitRel.Quotient Γ X := Quotient.mk _ x
  have he : f q ≤ 0 := hs.summable.le_tsum q
    (fun j _ => mul_nonneg (by positivity) (sq_nonneg _)) |>.trans_eq hs.tsum_eq
  have := hΓ q.out
  obtain ⟨a,ha⟩ := (show q.out ∈ orbit Γ x from Quotient.exact (Quotient.out_eq q))
  have hw : 0 < (Nat.card (stabilizer Γ q.out) : ℝ) := by exact_mod_cast Nat.card_pos
  change b x = 0
  by_contra hn
  have hne : b q.out ≠ 0 := by rw [← ha,hb]; exact hn
  exact (mul_pos (inv_pos.mpr hw) (pow_pos (norm_pos_iff.mpr hne) 2)).not_ge he

end
end Unfold

namespace Packet.Cuspidal
open GlobalEis Unfold Function MulAction
open scoped Classical ComplexConjugate
noncomputable section
variable {G I Z Γ X : Type} [Group Γ] [MulAction Γ X] {P : Subgroup Γ}
  {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}
  {lift : I → G → G} {tw : Family G} {J : G → Type} {move : ∀ g, J g → G}
  {s : Scale h U} {A : Data h w U lift tw move} {S : Samples s Z}

def Samples.supportSet (S : Samples s Z) (x : space h U) := (S.finite x).toFinset

structure Measure (A : Data h w U lift tw move) (S : Samples s Z)
    (P : Subgroup Γ) (X : Type) [MulAction Γ X] where
  finite : ∀ x : X, Finite (stabilizer Γ x)
  ne : ∀ z, Nonempty (J (S.pt z))
  orbit : ∀ z, J (S.pt z) → X
  coeff : Z → ℂ
  norm : ∀ z, coeff z * (Nat.card (J (S.pt z)) : ℂ) * conj (w (S.pt z)) = S.wt z
  trim : space h U → X → ℂ
  expand : ∀ x, Expansion P (fun z => J (S.pt z)) orbit (S.supportSet x)
    (fun z => coeff z * x.val (S.pt z)) (trim x)
  fixed : ∀ x, ∀ r : Γ, ∀ y : X, theta P (trim x) (r • y) = theta P (trim x) y
  eval : ∀ x z j, theta P (trim x) (orbit z j) = A.E x (move (S.pt z) j)
  full : ∀ x, theta P (trim x) = 0 → A.E x = 0

namespace Measure
variable (C : Measure A S P X)

lemma identity (x y : space h U) :
    integral Γ (theta P (C.trim x)) (theta P (C.trim y)) =
      conj (S.form (y.val + A.M y) x) := by
  have inst (z : Z) : Finite (J (S.pt z)) := A.fin _
  have := C.ne
  rw [unfolding P C.finite (C.expand x) (C.fixed y)]
  change _ = conj (S.pair _ _)
  rw [Samples.pair,tsum_eq_sum (s := S.supportSet x),map_sum]
  · apply Finset.sum_congr rfl
    intro z _
    simp only [C.eval,A.decomposition,map_mul,starRingEnd_self_apply,Pi.add_apply,Complex.conj_ofReal]
    rw [← C.norm z]
    ring
  intro z hz
  have hx : x.val (S.pt z) = 0 := by
    by_contra hv
    exact hz ((S.finite x).mem_toFinset.mpr hv)
  simp [hx]

include C in
theorem hermitian (x y : space h U) :
    S.form (A.M x) y = conj (S.form (A.M y) x) := by
  have e := integral_symm Γ (theta P (C.trim x)) (theta P (C.trim y))
  rw [C.identity,C.identity,starRingEnd_self_apply,map_add,map_add,Pi.add_apply,
    Pi.add_apply,map_add,S.hermitian x y] at e
  exact (add_left_cancel e).symm

include C in
theorem zero (x : space h U) (he : A.M x = -x.val) : A.E x = 0 := by
  have inst (z : Z) : Finite (J (S.pt z)) := A.fin _
  apply C.full
  apply Unfold.detect C.finite (C.fixed x)
  · exact (integrate_expansion P C.finite (C.expand x) (C.fixed x)).summable
  · rw [C.identity,he,add_neg_cancel,map_zero,Pi.zero_apply,map_zero]

def model (hs : ∀ e, s.a (!e) = (s.a e)⁻¹) (r : Reflects A) :
    Slices (space h U) G h w U := S.model hs r C.hermitian C.zero

end Measure
end
end Packet.Cuspidal