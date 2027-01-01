import Conjectures.LanglandsBridges.Assembly.ClearDenominator
namespace DanusWeil.Places
variable (F : Type) [Field F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation (AlgebraicClosure F) Γ)
local notation "AutF" => Gal(AlgebraicClosure F/F)
theorem extend_residue (q : ℕ) (g : AutF)
    (h : ∀ x : AlgebraicClosure F, (∀ t : AutF, v (t x) ≤ 1) → v (g x - x^q) < 1)
    (x : AlgebraicClosure F) (hx : v x ≤ 1) : v (g x - x^q) < 1 := by
  obtain ⟨y,hy,hu,hw⟩ := clear_denominator F v x hx
  have h1 : v (g y) = 1 := by
    have e : v (y^q) = 1 := by rw [map_pow,hy,one_pow]
    exact (v.map_eq_of_sub_lt ((h y hu).trans_eq e.symm)).trans e
  rw [← mul_one (v _),← h1,← map_mul,h1]
  rw [show (g x - x^q)*g y = (g (x*y) - (x*y)^q) - x^q*(g y - y^q) by
    rw [map_mul,mul_pow];ring]
  refine v.map_sub_lt (h _ hw) ?_
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hx)).trans_lt (h y hu)

theorem isometric (q : ℕ) (hq : q ≠ 0) (g : AutF)
    (h : ∀ x, v x ≤ 1 → v (g x - x^q) < 1) (x : AlgebraicClosure F) :
    v (g x) = v x := by
  have lt (a b) (hab : v a < v b) : v (g a) < v (g b) := by
    have hb : 0 < v b := zero_le.trans_lt hab
    have hp : 0 < v (g b) := v.pos_iff.mpr ((map_ne_zero_iff g g.injective).mpr (v.pos_iff.mp hb))
    have hu : v (a/b) < 1 := by rw [Valuation.map_div,div_lt_one₀ hb]; exact hab
    have hv := v.map_add_lt (h _ hu.le) (show v ((a/b)^q) < 1 by
      rw [map_pow];exact pow_lt_one₀ zero_le hu hq)
    rwa [sub_add_cancel,map_div₀,Valuation.map_div,div_lt_one₀ hp] at hv
  let f := fun n : ℕ => v ((g^n) x)
  have hf : (Set.range f).Finite := ((orbit_finite F x).image v).subset (by
    rintro _ ⟨n,rfl⟩
    exact ⟨(g^n) x,⟨g^n,rfl⟩,rfl⟩)
  have hn : ¬ Function.Injective f := fun hi => Set.infinite_range_of_injective hi hf
  rcases lt_trichotomy (v (g x)) (v x) with hl|he|hr
  · exfalso
    apply hn
    apply StrictAnti.injective
    apply strictAnti_nat_of_succ_lt
    intro n
    induction n with
    | zero => exact hl
    | succ n ih =>
      change v ((g^(n+1+1)) x) < v ((g^(n+1)) x)
      rw [pow_succ',pow_succ' g n]
      unfold f at ih
      rw [pow_succ' g n] at ih
      exact lt _ _ ih
  · exact he
  · exfalso
    apply hn
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero => exact hr
    | succ n ih =>
      change v ((g^(n+1)) x) < v ((g^(n+1+1)) x)
      rw [pow_succ' g (n+1),pow_succ' g n]
      unfold f at ih
      rw [pow_succ' g n] at ih
      exact lt _ _ ih
theorem local_lift (p n : ℕ) [Fact p.Prime] [CharP F p]
    (hq : ∀ x : F, v (algebraMap F _ x) ≤ 1 →
      v ((algebraMap F _ x)^(p^n) - algebraMap F _ x) < 1) :
    ∃ g : AutF, (∀ x, v (g x) = v x) ∧ ∀ x, v x ≤ 1 → v (g x - x^(p^n)) < 1 := by
  obtain ⟨g,hg⟩ := bounded_lift F v p n hq
  have hr := extend_residue F v _ g hg
  exact ⟨g,isometric F v _ (pow_ne_zero n (Fact.out : p.Prime).ne_zero) g hr,hr⟩
#print axioms local_lift
end DanusWeil.Places
