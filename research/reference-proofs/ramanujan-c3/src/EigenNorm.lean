import Conjectures.GeneralizedRamanujan.PureZeroTransport
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)

def UniformEntries : Prop :=
  ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ w, ‖l (ρ w x)‖ ≤ C

def UnitSpan (A : End ℂ V) : Prop :=
  Submodule.span ℂ {x | ∃ z : ℂ, ‖z‖ = 1 ∧ A x = z • x} = ⊤

theorem eigen_pow_action (g : W) (x : V) (z : ℂ) (h : ρ g x = z • x) (n : ℕ) :
    ρ (g ^ n) x = z ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,map_mul,mul_apply_eq_comp,h,map_smul,ih,smul_smul,mul_comm,pow_succ]

theorem inverse_eigen (g : W) {x : V} (hx : x ≠ 0) {z : ℂ} (h : ρ g x = z • x) :
    z ≠ 0 ∧ ρ g⁻¹ x = z⁻¹ • x := by
  have he := congrArg (ρ g⁻¹) h
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_smul] at he
  have hz : z ≠ 0 := by intro ez;rw [ez,zero_smul] at he;exact hx he
  exact ⟨hz,by nth_rw 2 [he];rw [inv_smul_smul₀ hz]⟩

theorem eigen_norm_le (hb : UniformEntries ρ) (g : W) {x : V} (hx : x ≠ 0)
    {z : ℂ} (h : ρ g x = z • x) : ‖z‖ ≤ 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  obtain ⟨C,hC⟩ := hb x l
  by_contra! ha
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / ‖l x‖) ha
  have hu := hC (g^n)
  rw [eigen_pow_action ρ g x z h,map_smul,norm_smul,norm_pow] at hu
  exact (not_lt.mpr hu) ((div_lt_iff₀ (norm_pos_iff.mpr hl)).mp hn)

theorem eigen_norm_eq (hb : UniformEntries ρ) (g : W) {x : V} (hx : x ≠ 0)
    {z : ℂ} (h : ρ g x = z • x) : ‖z‖ = 1 := by
  obtain ⟨hz,hi⟩ := inverse_eigen ρ g hx h
  have h' := eigen_norm_le ρ hb _ hx hi
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr hz)] at h'
  exact le_antisymm (eigen_norm_le ρ hb g hx h) h'
