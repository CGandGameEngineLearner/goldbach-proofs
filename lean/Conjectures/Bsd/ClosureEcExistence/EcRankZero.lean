import Conjectures.Bsd.ClosureEcExistence.EcBuildEnv
import Conjectures.Bsd.ClosureEcExistence.EcCosTwist
import Conjectures.Bsd.ClosureEcExistence.EcFrozenEnvTransfer

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Existence blob 3cb6e24d29bc1eeb69a32125d95a879a1838f16c.
-- Explicit local norm calculation and frozen-environment transfer.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Existence

variable {a b : ℤ}

private lemma quarterForRankZero {d : ℤ} (h : d = 1 + 16*a + 64*b) :
    On (d^2*a) (d^3*b) ((d:ℂ) / 4) ((d:ℂ)^2 / 8) := by
  unfold On
  have hc : (d:ℂ) = 1 + 16*a + 64*b := by exact_mod_cast h
  push_cast
  linear_combination (d:ℂ)^3 / 64 * hc

private lemma deepTwistPoint {M : Model} {d : ℤ} (odd : ¬2 ∣ d)
    {P : Pt} (ne : P ≠ 0) (hx : M.T.x P = (d:ℂ)/4) :
    ¬ IsOfFinAddOrder P := by
  intro ht
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨e⟩ := nonempty_ringEquiv_Cp p
  have unit := (World.v_int_unit e d).mpr (by exact_mod_cast odd)
  have hv : (World.fin e).v (M.T.x P) = (4:ℝ) := by
    rw [hx, show (4:ℂ) = (p.val:ℂ)^2 by norm_num [p],
      map_div₀,map_pow,unit,World.v_p]
    norm_num [p]
  have hsq := M.rho_x (.fin e) ne
  rw [hv,max_eq_right (by norm_num : (1:ℝ) ≤ 4)] at hsq
  have hsq' : M.rho (.fin e) P ^ 2 = (1:ℝ)/4 := by
    linarith only [hsq]
  have h4 : M.rho (.fin e) P ^ 4 = (1:ℝ)/16 := by
    calc
      _ = (M.rho (.fin e) P ^ 2)^2 := by ring
      _ = _ := by rw [hsq']; norm_num
  have ht' := M.rho_tors e ne ht
  rw [h4] at ht'
  norm_num [p] at ht'

theorem rank_zero_frozen (hd : 4*a^3 + 27*b^2 ≠ 0) :
    ∃ E : Conjectures.Bsd.SeedEc.Env, E.Matches (shortCurve a b) 0 := by
  let d := 1 + 16*a + 64*b
  have odd : ¬2 ∣ d := by unfold d; omega
  have dn : d ≠ 0 := by
    intro h0
    exact odd (by rw [h0]; exact dvd_zero _)
  have smooth : 4*(d^2*a)^3 + 27*(d^3*b)^2 ≠ 0 := by
    rw [discr_twist]
    exact mul_ne_zero (pow_ne_zero _ dn) hd
  obtain ⟨T,h⟩ := exists_fits smooth
  let M := h.model
  obtain ⟨P,ne,hx,hy⟩ := M.curve.exists_pt (quarterForRankZero (a:=a) (b:=b) (d:=d) rfl)
  rw [Model.curve_x] at hx
  rw [Model.curve_y] at hy
  have rp : M.Rational P := by
    intro g
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,hx,map_div₀,map_intCast,map_ofNat]
    · rw [Model.curve_y,M.auto_y,hy,map_div₀,map_pow,map_intCast,map_ofNat]
  let s : Steps 1 →+ Pt :=
    { toFun := fun x => x 0 • P
      map_zero' := zero_smul _ _
      map_add' := fun _ _ => add_smul .. }
  have inj : Function.Injective s := by
    intro x y eq
    ext i
    rw [Subsingleton.elim i 0]
    exact (injective_zsmul_iff_not_isOfFinAddOrder.mpr (deepTwistPoint odd ne hx)) eq
  have rat x : M.Rational (s x) := by
    intro g
    change M.auto g (x 0 • P) = _
    rw [map_zsmul,rp g]
    rfl
  obtain ⟨E,ha,hb,_,rad,gen,hgen,ho⟩ :=
    Model.env_tuned (E:=M) (r:=1) (rad:=d) (a:=s) (by decide) dn inj rat
  have hm : E.Matches (shortCurve a b) 0 := by
    refine ⟨.inl rfl, E.cos_twist ?_ ?_⟩
    · rw [rad]; exact ha
    · rw [rad]; exact hb
  obtain ⟨F,_,_,_,_,hF⟩ :=
    Conjectures.Bsd.SeedEc.Transfer.exists_frozenEnv (E:=E) gen hgen ho
  exact ⟨F,hF _ _ hm⟩

end OAI.NumberTheory.RankCircuits.EC.Existence
