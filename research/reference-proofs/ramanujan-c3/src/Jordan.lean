import EigenNorm
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)


theorem jordan_action (g : W) (x y : V) (z : ℂ) (hx : ρ g x = z • x)
    (hy : ρ g y = x + z • y) (n : ℕ) :
    ρ (g^(n+1)) y = ((n+1 : ℕ) : ℂ) • (z^n • x) + z^(n+1) • y := by
  induction n with
  | zero => simp [hy]
  | succ n ih =>
    rw [pow_succ g (n+1),map_mul,mul_apply_eq_comp,hy,map_add,map_smul,ih,
      eigen_pow_action ρ g x z hx,smul_add,smul_comm z,smul_smul z,smul_smul z,
      ← pow_succ',← pow_succ',Nat.cast_succ (n+1),add_smul,one_smul]
    rw [← add_assoc,add_comm (z^(n+1) • x)]

theorem no_jordan (hb : UniformEntries ρ) (g : W) (z : ℂ) (y : V)
    (h : ((ρ g - z • 1)^2 : End ℂ V) y = 0) : (ρ g - z • 1) y = 0 := by
  let x := (ρ g - z • 1) y
  have hx : ρ g x = z • x := by
    rw [sq,mul_apply_eq_comp] at h
    change (ρ g - z • 1) x = 0 at h
    rwa [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at h
  have hy : ρ g y = x + z • y := by simp [x]
  by_contra hn
  have hz := eigen_norm_eq ρ hb g (x := x) hn hx
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ (show x ≠ 0 from hn)
  obtain ⟨C,hC⟩ := hb y l
  obtain ⟨n,hN⟩ := exists_nat_gt ((C + ‖l y‖) / ‖l x‖)
  have e := congrArg l (jordan_action ρ g x y z hx hy n)
  rw [map_add,map_smul,map_smul,map_smul] at e
  have b := (norm_sub_le (l (ρ (g^(n+1)) y)) (z^(n+1) • l y)).trans
    (add_le_add_left (hC _) _)
  rw [e,add_sub_cancel_right,norm_smul,norm_smul,norm_smul,norm_pow,norm_pow,hz,
    one_pow,one_pow,one_mul,one_mul,Complex.norm_natCast] at b
  have q := (div_lt_iff₀ (norm_pos_iff.mpr hl)).mp hN
  push_cast at b
  nlinarith [norm_nonneg (l x)]
