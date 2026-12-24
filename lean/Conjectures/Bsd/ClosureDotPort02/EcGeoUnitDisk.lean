import Conjectures.Bsd.ClosureDotPort02.EcThetaEllCost
import Mathlib.Algebra.Group.ForwardDiff
/- SPDX-License-Identifier: Apache-2.0 -/
/- Direct factor proof of the unit disk Schwarz estimate. Uses the actual
   regular elliptic functions and section factorization, and the good finite
   metric. The original EC/DiskMax development (openai/math
   25d68c071b4859f800ddbe07a3d51f37830104d2,
   8edd5b2d930903380b65747f201b8aa03845d50b) proves a more general disk result.
   Here the regular denominator has no roots in the unit disk, so its
   normalized cost is constant there. A zero of the numerator at the origin
   supplies the Schwarz factor directly. -/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

open Filter Topology fwdDiff

variable (E : Geo) {p : Nat.Primes} (e : ℂ ≃+* Cp p)

private lemma finite_value_between {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ z, a < (World.fin e).v z ∧ (World.fin e).v z < b := by
  let c := (p.val : ℂ)⁻¹
  have u : 1 < (World.fin e).v c := by
    dsimp only [c]
    rw [map_inv₀,World.v_p,inv_inv]
    exact_mod_cast p.prop.one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((World.fin e).v c) (one_lt_div ha |>.mpr h)
  have n0 : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [pow_zero] at hn
    exact u.not_gt hn)
  rw [div_pow,lt_div_iff₀ (pow_pos ha _)] at hn
  obtain ⟨m,l,r⟩ := exists_mem_Ico_zpow (pow_pos ha n) u
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m+1)) n0
  refine ⟨z,?_⟩
  rw [←pow_lt_pow_iff_left₀ ha.le ((World.fin e).v.nonneg _) n0.ne',
    ←pow_lt_pow_iff_left₀ ((World.fin e).v.nonneg _) (ha.trans h).le n0.ne',←map_pow,hz,map_zpow₀]
  refine ⟨r,?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans u).ne']
  exact (mul_le_mul_of_nonneg_right l ((World.fin e).v.nonneg _)).trans_lt (by rwa [mul_comm])

private lemma exists_rho_near_one {a : ℝ} (ha : a < 1) :
    ∃ P, a < E.rho (World.fin e) P ∧ E.rho (World.fin e) P < 1 := by
  have hm : 0 < max a (1/2 : ℝ) := (by norm_num : 0 < (1/2 : ℝ)).trans_le (le_max_right _ _)
  have hl : max a (1/2 : ℝ) < 1 := max_lt ha (by norm_num)
  obtain ⟨z,l,r⟩ := finite_value_between e hm hl
  have hz0 := hm.trans l
  obtain ⟨P,np,x⟩ := E.T.x_surj (z⁻¹ ^ 2)
  have h := E.rho_x (World.fin e) np
  have hi : 1 < ((World.fin e).v z)⁻¹ := (one_lt_inv₀ hz0).mpr r
  have hs : 1 ≤ ((World.fin e).v z)⁻¹ ^ 2 := by
    nlinarith only [sq_nonneg (((World.fin e).v z)⁻¹-1),hi]
  rw [x,map_pow,map_inv₀,max_eq_right hs,inv_pow,←div_eq_mul_inv] at h
  have hsquare : E.rho (World.fin e) P ^ 2 = (World.fin e).v z ^ 2 := by
    simpa only [one_mul] using (div_eq_iff (pow_ne_zero 2 hz0.ne')).mp h
  have eq : E.rho (World.fin e) P = (World.fin e).v z :=
    (pow_left_inj₀ (E.rho_nonneg ..) hz0.le (by decide : (2:ℕ) ≠ 0)).mp hsquare
  refine ⟨P, ?_⟩
  rw [eq]
  exact ⟨(le_max_left _ _).trans_lt l,r⟩

lemma rho_sub_of_lt {X Y : Pt} (h : E.rho (World.fin e) X < E.rho (World.fin e) Y) :
    E.rho (World.fin e) (X-Y) = E.rho (World.fin e) Y := by
  have h1 := E.rho_ultra (World.fin e) X (-Y)
  rw [← sub_eq_add_neg,E.rho_neg,max_eq_right h.le] at h1
  have h2 := E.rho_ultra (World.fin e) (X-Y) (-X)
  rw [show X-Y + -X = -Y by abel,E.rho_neg,E.rho_neg] at h2
  refine le_antisymm h1 ?_
  by_contra! h3
  exact (not_lt_of_ge h2) (max_lt h3 h)

def unitRim : Filter Z := comap (fun x ↦ E.rho (World.fin e) (pr x)) (𝓝[<] (1:ℝ))

lemma unitRim_lim : Tendsto (fun x ↦ E.rho (World.fin e) (pr x)) (E.unitRim e) (𝓝 1) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

lemma unitRim_lt : ∀ᶠ x in E.unitRim e, E.rho (World.fin e) (pr x) < 1 :=
  tendsto_comap self_mem_nhdsWithin

lemma unitRim_gt {a : ℝ} (h : a < 1) :
    ∀ᶠ x in E.unitRim e, a < E.rho (World.fin e) (pr x) :=
  E.unitRim_lim e (lt_mem_nhds h)

lemma unitRim_neBot : (E.unitRim e).NeBot := by
  apply comap_neBot_iff.mpr
  intro s hs
  obtain ⟨a,l,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  obtain ⟨P,b⟩ := E.exists_rho_near_one e l
  exact ⟨P.up,h (by simpa only [pr_up,Set.mem_Ioo] using b)⟩

variable (good : E.Good p)
include good

/-- The absolute value of a regular elliptic function on the good unit disk
is a nonnegative constant times the product of the distances to a finite
list of zeros. The regular denominator contributes only a constant. -/
theorem ell_unit_factor {f : Pt → ℂ} (hf : E.T.Ell {P | E.rho (World.fin e) P < 1} f) :
    ∃ (n : ℕ) (A : Fin n → Pt) (c : ℝ), 0 ≤ c ∧
      ∀ P, E.rho (World.fin e) P < 1 → (World.fin e).v (f P) = c * ∏ i, E.rho (World.fin e) (P-A i) := by
  obtain ⟨d,z,N,D,hN,hD,he⟩ := hf.sections
  obtain ⟨A,a,ha,hNA⟩ := E.cost_bound_factor (World.fin e) hN
  obtain ⟨C,b,hb,hDC⟩ := E.cost_bound_factor (World.fin e) hD
  have disk_mem (P : Pt) (hp : E.rho (World.fin e) P < 1) :
      pr P.up ∈ {Q : Pt | E.rho (World.fin e) Q < 1} := by
    change E.rho (World.fin e) (pr P.up) < 1
    rw [pr_up]
    exact hp
  have far (i : Fin d.toNat) : 1 ≤ E.rho (World.fin e) (C i) := by
    by_contra h
    have hn := (he (C i).up (disk_mem (C i) (lt_of_not_ge h))).1
    have hv := hDC (C i).up
    rw [pr_up] at hv
    have hz : (∏ j, E.delta (World.fin e) (C i - C j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hz,mul_zero] at hv
    exact hn ((E.cost_zero (World.fin e) d z (C i).up _).mp hv)
  let k := b * ∏ i, E.rho (World.fin e) (C i)
  have formD (P : Pt) (hp : E.rho (World.fin e) P < 1) :
      (World.fin e).v (D P.up) / E.weight (World.fin e) d z P.up = k := by
    rw [hDC,pr_up]
    dsimp only [k]
    simp only [E.delta_good e good]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => E.rho_sub_of_lt e (hp.trans_le (far i)))
  have h0 : E.rho (World.fin e) (0 : Pt) < 1 := by simp
  have hk : 0 < k := by
    rw [← formD 0 h0]
    exact div_pos ((World.fin e).v.pos ((he (0 : Pt).up (disk_mem 0 h0)).1))
      (E.weight_pos ..)
  refine ⟨d.toNat,A,a/k,div_nonneg ha hk.le,fun P hp => ?_⟩
  have hn := hNA P.up
  simp only [pr_up,E.delta_good e good] at hn
  have hrel := (he P.up (disk_mem P hp)).2
  rw [pr_up] at hrel
  rw [hrel,map_mul,mul_div_assoc,formD P hp] at hn
  calc
    _ = (a * ∏ i, E.rho (World.fin e) (P-A i)) / k := (eq_div_iff hk.ne').mpr hn
    _ = _ := by rw [mul_comm a, mul_div_assoc, mul_comm]

theorem ell_schwarz_unit {f : Pt → ℂ} (hf : E.T.Ell {P | E.rho (World.fin e) P < 1} f)
    (h0 : f 0 = 0) {B : ℝ} (hB : ∀ P, E.rho (World.fin e) P < 1 → (World.fin e).v (f P) ≤ B)
    {X : Pt} (hx : E.rho (World.fin e) X < 1) :
    (World.fin e).v (f X) ≤ B * E.rho (World.fin e) X := by
  classical
  obtain ⟨n,A,c,hc,hform⟩ := E.ell_unit_factor e good hf
  have hzero : E.rho (World.fin e) (0 : Pt) < 1 := by simp
  have hb : 0 ≤ B := ((World.fin e).v.nonneg _).trans (hB 0 hzero)
  by_cases hc0 : c = 0
  · rw [hform X hx,hc0,zero_mul]
    exact mul_nonneg hb (E.rho_nonneg ..)
  have hz := hform 0 hzero
  rw [h0,map_zero] at hz
  obtain ⟨k,mem,hk⟩ := Finset.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp hz.symm).resolve_left hc0)
  have hk0 : A k = 0 := by
    simpa only [zero_sub,E.rho_neg,E.rho_eq_zero] using hk
  letI : (E.unitRim e).NeBot := E.unitRim_neBot e
  have hev : ∀ᶠ y in E.unitRim e, ∀ i, E.rho (World.fin e) (X-A i) ≤ E.rho (World.fin e) (pr y-A i) :=
    eventually_all.mpr (fun i => by
      by_cases hA : E.rho (World.fin e) (A i) < 1
      · filter_upwards [E.unitRim_gt e hA,E.unitRim_gt e hx] with y ay xy
        rw [E.rho_sub_swap (World.fin e) (pr y) (A i),E.rho_sub_of_lt e ay]
        exact (by simpa only [sub_eq_add_neg,E.rho_neg] using E.rho_ultra (World.fin e) X (-A i)
          : E.rho (World.fin e) (X-A i) ≤ max (E.rho (World.fin e) X) (E.rho (World.fin e) (A i))).trans
          (max_le xy.le ay.le)
      · filter_upwards [E.unitRim_lt e] with y hy
        rw [E.rho_sub_of_lt e (hx.trans_le (le_of_not_gt hA)),
          E.rho_sub_of_lt e (hy.trans_le (le_of_not_gt hA))])
  have t : 1 * (World.fin e).v (f X) ≤ B * E.rho (World.fin e) X := by
    apply le_of_tendsto ((E.unitRim_lim e).mul_const ((World.fin e).v (f X)))
    filter_upwards [hev,E.unitRim_lt e] with y cmp hy
    have fp := (Finset.mul_prod_erase Finset.univ (fun i => E.rho (World.fin e) (X-A i)) mem).symm
    have fq := (Finset.mul_prod_erase Finset.univ (fun i => E.rho (World.fin e) (pr y-A i)) mem).symm
    rw [hk0,sub_zero] at fp fq
    have hprod : (∏ i ∈ (Finset.univ : Finset (Fin n)).erase k, E.rho (World.fin e) (X-A i)) ≤
        ∏ i ∈ (Finset.univ : Finset (Fin n)).erase k, E.rho (World.fin e) (pr y-A i) :=
      Finset.prod_le_prod₀ (fun _ _ => E.rho_nonneg ..) (fun i _ => cmp i)
    have hpq : (∏ i, E.rho (World.fin e) (X-A i)) * E.rho (World.fin e) (pr y) ≤
        (∏ i, E.rho (World.fin e) (pr y-A i)) * E.rho (World.fin e) X := by
      rw [fp,fq]
      calc
        _ = E.rho (World.fin e) (pr y) * (∏ i ∈ (Finset.univ : Finset (Fin n)).erase k,
            E.rho (World.fin e) (X-A i)) * E.rho (World.fin e) X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod (E.rho_nonneg ..)) (E.rho_nonneg ..)
    calc
      _ = (c * ∏ i, E.rho (World.fin e) (X-A i)) * E.rho (World.fin e) (pr y) := by
        rw [hform X hx]
        ring
      _ ≤ (c * ∏ i, E.rho (World.fin e) (pr y-A i)) * E.rho (World.fin e) X := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpq hc
      _ = (World.fin e).v (f (pr y)) * E.rho (World.fin e) X := by rw [hform _ hy]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hB _ hy) (E.rho_nonneg ..)
  simpa only [one_mul] using t

theorem ell_lipschitz_unit {f : Pt → ℂ} (hf : E.T.Ell {P | E.rho (World.fin e) P < 1} f)
    {B : ℝ} (hB : ∀ P, E.rho (World.fin e) P < 1 → (World.fin e).v (f P) ≤ B)
    {P Q : Pt} (hp : E.rho (World.fin e) P < 1) (hq : E.rho (World.fin e) Q < 1) :
    (World.fin e).v (f P - f Q) ≤ B * E.rho (World.fin e) (P-Q) := by
  have hadd (X : Pt) (hx : E.rho (World.fin e) X < 1) : E.rho (World.fin e) (X+Q) < 1 :=
    (E.rho_ultra (World.fin e) X Q).trans_lt (max_lt hx hq)
  have hg := (hf.translate Q (s' := {P | E.rho (World.fin e) P < 1}) hadd).sub (E.T.ell_const (f Q))
  have hgb (X : Pt) (hx : E.rho (World.fin e) X < 1) : (World.fin e).v (f (X+Q) - f Q) ≤ B := by
    have h := (World.fin e).v_sub (f (X+Q)) (f Q)
    rw [World.loss_fin,one_mul] at h
    exact h.trans (max_le (hB _ (hadd X hx)) (hB Q hq))
  have hd : E.rho (World.fin e) (P-Q) < 1 := by
    rw [sub_eq_add_neg]
    exact (E.rho_ultra (World.fin e) P (-Q)).trans_lt (max_lt hp (by simpa only [E.rho_neg] using hq))
  simpa only [sub_add_cancel] using
    E.ell_schwarz_unit e good hg (by simp) hgb hd

omit good in
private lemma rho_zsmul_le_unit (n : ℤ) (P : Pt) :
    E.rho (World.fin e) (n • P) ≤ E.rho (World.fin e) P := by
  rcases n with n | n
  · exact E.rho_nsmul_le ..
  · rw [negSucc_zsmul,E.rho_neg]
    exact E.rho_nsmul_le ..

theorem ell_difference_unit {y : Pt} (hy : E.rho (World.fin e) y < 1) (d : ℕ) (i : ℤ)
    {f : Pt → ℂ} {B : ℝ} (hf : E.T.Ell {z | E.rho (World.fin e) z < 1} f)
    (hB : ∀ z, E.rho (World.fin e) z < 1 → (World.fin e).v (f z) ≤ B) :
    (World.fin e).v (Δ_[1]^[d] (fun j ↦ f (j • y)) i) ≤ B * E.rho (World.fin e) y ^ d := by
  induction d generalizing f B with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,mul_one]
    exact hB _ ((E.rho_zsmul_le_unit e i y).trans_lt hy)
  | succ d ih =>
    have hadd z (hz : E.rho (World.fin e) z < 1) : E.rho (World.fin e) (z+y) < 1 :=
      (E.rho_ultra (World.fin e) z y).trans_lt (max_lt hz hy)
    let g z := f (z+y) - f z
    rw [Function.iterate_succ_apply,
      show Δ_[1] (fun j : ℤ ↦ f (j • y)) = fun j ↦ g (j • y) by
        ext; rw [fwdDiff,add_smul,one_smul],
      pow_succ',←mul_assoc]
    refine ih ((hf.translate y hadd).sub hf) ?_
    intro z hz
    simpa [g] using E.ell_lipschitz_unit e good hf hB (hadd z hz) hz

end OAI.NumberTheory.RankCircuits.EC.Geo
