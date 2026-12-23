import Conjectures.Bsd.ClosureEcExistence.EcGrowth
import Conjectures.Bsd.ClosureEcExistence.EcHeight

/-!
# Unramifiedness outside a fixed set
-/

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Inertia blob b4a8eff2aa428ea355b39a6b1e26c9221646fb75.
-- Explicit local ultrametric estimates; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Aut

variable {p : Nat.Primes} {S : Subfield ℂ}
  {e : ℂ ≃+* Cp p} {g : G} {n : ℕ}


namespace Aut

def Inertia (S : Subfield ℂ) (e : ℂ ≃+* Cp p) (g : G) : Prop :=
  ∀ x ∈ S, (World.fin e).v x ≤ 1 → (World.fin e).v (g x - x) < 1

lemma unramified [NumberField S]
    (h : ∀ (e : ℂ ≃+* Cp p) g, Inertia S e g → g ∈ fixes S) :
    UnramifiedAt S p := by
  have : Countable S := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  intro V σ a
  obtain ⟨e,he⟩ := extend_pair_Cp S.subtype V
  obtain ⟨g,hg⟩ := extend_pair S.subtype (S.subtype.comp σ.toRingHom)
  have f := h e g (by
    intro x hx
    change ‖e (S.subtype ⟨x,hx⟩)‖ ≤ 1 → ‖e (g (S.subtype ⟨x,hx⟩) - S.subtype ⟨x,hx⟩)‖ < 1
    rw [map_sub,he,hg,RingHom.comp_apply,he]
    exact a _)
  exact AlgEquiv.ext fun x => Subtype.ext ((hg x).symm.trans (f _ x.property))

lemma unity_close (hn : (World.fin e).v (n:ℂ) = 1) {z : ℂ} (hz : z ^ n = 1) (hc : (World.fin e).v (z-1) < 1) :
    z = 1 := by
  have hzle : (World.fin e).v z ≤ 1 := by
    have h := World.v_add (World.fin e) (z-1) 1
    rw [sub_add_cancel,World.loss_fin,one_mul,map_one,max_eq_right hc.le] at h
    exact h
  have h (k : ℕ) : (World.fin e).v ((∑ i ∈ Finset.range k, z ^ i) - k) < 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [geom_sum_succ]
      rw [show ∀ S : ℂ, z * S + 1 - (k.succ:ℂ) = (S-k) * z + k*(z-1) by
        intro S; push_cast; ring]
      let A : ℂ := (∑ i ∈ Finset.range k, z^i) - k
      have hA : (World.fin e).v A < 1 := ih
      have hk : (World.fin e).v (k:ℂ) ≤ 1 := by
        rw [World.v_nat_fin]
        exact IsUltrametricDist.norm_natCast_le_one _ k
      have hAz : (World.fin e).v (A*z) < 1 := by
        rw [map_mul]
        calc
          _ ≤ (World.fin e).v A * 1 := mul_le_mul_of_nonneg_left hzle ((World.fin e).v.nonneg A)
          _ < 1 := by simpa only [mul_one] using hA
      have hK : (World.fin e).v ((k:ℂ)*(z-1)) < 1 := by
        rw [map_mul]
        calc
          _ ≤ 1 * (World.fin e).v (z-1) := mul_le_mul_of_nonneg_right hk ((World.fin e).v.nonneg (z-1))
          _ < 1 := by simpa only [one_mul] using hc
      change (World.fin e).v (A*z + (k:ℂ)*(z-1)) < 1
      have hadd : (World.fin e).v (A*z + (k:ℂ)*(z-1)) ≤
          max ((World.fin e).v (A*z)) ((World.fin e).v ((k:ℂ)*(z-1))) := by
        simpa only [World.loss_fin,one_mul] using World.v_add (World.fin e) (A*z) ((k:ℂ)*(z-1))
      exact hadd.trans_lt (max_lt hAz hK)
  by_contra he
  simpa [geom_sum_eq he,hz,hn] using h n

lemma Inertia.radical (h : Inertia S e g) (hn : (World.fin e).v (n:ℂ) = 1)
    {x : ℂ} (xs : x ∈ S) (unit : (World.fin e).v x = 1)
    (hx : (g x / x) ^ n = 1) : g x = x := by
  have nz : x ≠ 0 := by
    intro hx0
    rw [hx0,map_zero] at unit
    norm_num at unit
  rw [← div_eq_one_iff_eq nz]
  apply unity_close hn hx
  rw [div_sub_one nz,map_div₀,unit,div_one]
  exact h x xs unit.le

lemma Inertia.radical_normalize (h : Inertia S e g) (hn : (World.fin e).v (n:ℂ) = 1)
    {x : ℂ} (xs : x ∈ S) (hx : (g x / x) ^ n = 1) (nz : x ≠ 0)
    {a : ℂ} (am : a ∈ S) (norm : (World.fin e).v a = (World.fin e).v x) (fixed : g a = a) :
    g x = x := by
  have an : a ≠ 0 := by
    intro ha
    have h0 : (World.fin e).v x = 0 := by rw [←norm,ha,map_zero]
    exact nz ((World.fin e).v.eq_zero.mp h0)
  have unit : (World.fin e).v (x/a) = 1 := by
    rw [map_div₀,norm,div_self ((World.fin e).v.pos nz).ne']
  have he : g (x/a) / (x/a) = g x / x := by rw [map_div₀,fixed,div_div_div_cancel_right₀ an]
  rw [← div_eq_one_iff_eq nz, ← he]
  exact (div_eq_one_iff_eq (div_ne_zero nz an)).mpr
    (h.radical hn (S.div_mem xs am) unit (by rwa [he]))

lemma Inertia.integral (h : Inertia S e g) {x : ℂ} (xs : x ∈ S) :
    (World.fin e).v (g x) ≤ 1 ↔ (World.fin e).v x ≤ 1 := by
  constructor
  · intro b
    by_contra! hx
    have hxi : (World.fin e).v (x⁻¹) < 1 := by
      rw [map_inv₀,←one_div]
      exact (div_lt_one (zero_lt_one.trans hx)).mpr hx
    have c := h _ (S.inv_mem xs) hxi.le
    rw [map_inv₀] at c
    have ng : g x ≠ 0 := by
      intro h0
      rw [(map_eq_zero g).mp h0,map_zero] at hx
      norm_num at hx
    have hg := World.v_add (World.fin e) ((g x)⁻¹-x⁻¹) x⁻¹
    rw [sub_add_cancel,World.loss_fin,one_mul] at hg
    have hgi : (World.fin e).v ((g x)⁻¹) < 1 := hg.trans_lt (max_lt c hxi)
    rw [map_inv₀,←one_div] at hgi
    exact (not_lt_of_ge b) ((div_lt_one ((World.fin e).v.pos ng)).mp hgi)
  · intro b
    have hg := World.v_add (World.fin e) (g x-x) x
    rw [sub_add_cancel,World.loss_fin,one_mul] at hg
    exact hg.trans (max_le (h x xs b).le b)

end Aut

namespace Base
variable {E : Base}

lemma inertia_point (h : Inertia (E.field n) e g) (good : E.Good p)
    (hn : (World.fin e).v (n:ℂ) = 1) {P} (hp : P ∈ E.level n) :
    E.auto g P = P := by
  rw [← sub_eq_zero]
  by_contra ne
  have u := E.rho_grid_unit (World.fin e) hn (E.drift_grid g hp) ne
  have x := E.in_field (.x _ hp)
  have y := E.in_field (.y _ hp)
  have eq : E.rho (World.fin e) (E.auto g P) = 1 ↔ E.rho (World.fin e) P = 1 := by
    rw [Model.rho_eq_one,Model.rho_eq_one,E.auto_x,h.integral x]
    simp
  have hmax : 1 ≤ max (E.rho (World.fin e) (E.auto g P)) (E.rho (World.fin e) P) := by
    simpa only [u,World.loss_fin,one_mul] using (E.rho_sub_rules (World.fin e) (E.auto g P) P).1
  have r : E.rho (World.fin e) P = 1 := by
    by_contra hnP
    have hnQ : E.rho (World.fin e) (E.auto g P) ≠ 1 := fun h => hnP (eq.mp h)
    exact (not_lt_of_ge hmax) (max_lt
      ((E.rho_le_one (World.fin e) (E.auto g P)).lt_of_ne hnQ)
      ((E.rho_le_one (World.fin e) P).lt_of_ne hnP))
  have lo := E.xy_lower (World.fin e) (eq.mpr r) r
  rw [good.unit,u,E.auto_x,E.auto_y] at lo
  obtain ⟨bx,by'⟩ := E.xy_int (World.fin e) r
  simp only [Real.sqrt_one,one_mul] at lo
  exact (not_lt_of_ge lo) (max_lt (h _ x bx) (h _ y by'))

namespace Tune
variable {ι : Type} (T : Tune E ι) [NeZero n]
include T

lemma inertia_lead (h : Inertia (E.field n) e g) (good : E.Good p)
    (hn : (World.fin e).v (condN n:ℂ) = 1) {z} (hz : pr z ∈ E.level n)
    (hp : E.auto g (pr z) = pr z) :
    g (E.T.lead z) = E.T.lead z := by
  rcases eq_or_ne (pr z) 0 with zero|ne
  · rw [E.T.lead_of_period zero]
    rcases sq_eq_one_iff.mp (eps_sq zero) with e|e <;> simp [e]
  have norm : (World.fin e).v (E.T.lead z) = E.rho (World.fin e) (pr z) := by
    rw [E.T.lead_of_ne ne,E.metric,E.logN_fin _ hz,Real.exp_zero,mul_one,E.delta_good _ good]
  have pow := T.diagonal_pow hz hp
  have mem := E.in_field (.lead _ hz)
  rcases (E.rho_le_one (World.fin e) (pr z)).eq_or_lt with eq|lt
  · exact h.radical hn mem (norm.trans eq) pow
  refine h.radical_normalize hn mem pow (E.T.lead_ne _) ?_
    ((E.v_param (World.fin e) lt).trans norm.symm) ?_
  · exact (E.field n).div_mem (E.in_field (.x _ hz)) (E.in_field (.y _ hz))
  · rw [Model.param,map_div₀,← E.auto_x,← E.auto_y,hp]

lemma inertia (h : Inertia (E.field n) e g)
    (hp : p ∉ E.bad) (cop : Nat.Coprime p.val n) :
    g ∈ E.Fix n := by
  have good := E.clean_good p hp
  have hn := (World.v_nat_unit e n).mpr (p.prop.coprime_iff_not_dvd.mp cop)
  have two := (World.v_nat_unit e 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_lt_of_le (by decide) good.1))
  have hd : (World.fin e).v (condN n:ℂ) = 1 := by
    rw [condN,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,two,hn]; simp
  refine E.mem_Fix ?_ ?_ (fun _ => inertia_point h good hn)
    (fun _ hz => T.inertia_lead h good hd hz (inertia_point h good hn hz))
  · have unit : (World.fin e).v E.root ^ 2 = 1 := by
      rw [← map_pow,E.root_sq]
      exact (World.v_int_unit ..).mpr (E.clean_rad _ hp)
    have uroot : (World.fin e).v E.root = 1 :=
      (pow_left_inj₀ ((World.fin e).v.nonneg E.root) zero_le_one (by decide : 2 ≠ 0)).mp
        (by simpa only [one_pow] using unit)
    apply h.radical two (E.in_field .root) uroot
    rw [div_pow,← map_pow,E.root_sq,map_intCast,div_self]
    exact_mod_cast E.rad_ne
  · intro z hz
    apply h.radical hd (E.in_field (.unity _ hz)) (World.v_of_pow (World.fin e) (NeZero.pos _) hz)
    rw [div_pow,← map_pow,hz,map_one,div_one]

lemma unr [Finite ι] (hp : p ∉ E.bad) (cop : Nat.Coprime p.val n) :
    UnramifiedAt (E.field n) p :=
  have := (T.arithmetic n).1
  unramified (fun _ _ h => T.inertia h hp cop)

end Tune
end Base
end OAI.NumberTheory.RankCircuits.EC
