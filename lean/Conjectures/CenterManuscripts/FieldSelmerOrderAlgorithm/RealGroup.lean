import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

theorem bound_tors {A : Type} [AddCommGroup A] (τ : A →+ A)
    (hτ : ∀ x, τ (τ x) = x) (hd : ∀ x, τ x = x → ∀ n : ℕ,
      ∃ y, τ y = y ∧ (2^n : ℕ) • y = 2 • x)
    {m : ℕ} (hm : m ≠ 0) {P c : A} (hc : m • c = 0) (he : τ P - P = c) :
    ∃ t, (4*m) • t = 0 ∧ τ t - t = c := by
  obtain ⟨n,k,⟨s,hk⟩,hn⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have he' : τ P = c + P := sub_eq_iff_eq_add.mp he
  have ha : τ c = -c := by rw [← he,map_sub,hτ,neg_sub]
  have hr : τ (m • P) = m • P := by rw [map_nsmul,he',smul_add,hc,zero_add]
  obtain ⟨y,hy,hdy⟩ := hd _ hr (n+1)
  have ht : (2*m) • y = (2*m) • (k • P) := by
    calc
      _ = k • ((2^(n+1):ℕ) • y) := by rw [←mul_smul, hn,pow_succ]; ring_nf
      _ = _ := by rw [hdy, ←mul_smul,←mul_smul,←mul_smul];ring_nf
  refine ⟨k • P - y + s • c,?_,?_⟩
  · rw [smul_add,smul_sub, show 4*m=2*(2*m) by ring,mul_smul (2:ℕ) (2*m),
      mul_smul (2:ℕ) (2*m) y,ht,sub_self,zero_add,smul_comm _ s,
      mul_smul (2:ℕ) (2*m),mul_smul (2:ℕ) m,hc,smul_zero,smul_zero,smul_zero]
  · rw [map_add,map_sub,map_nsmul,map_nsmul,ha,hy,he',smul_add,smul_neg,hk,add_smul,
      mul_smul,one_smul,two_smul]
    abel

end RealSel
end
