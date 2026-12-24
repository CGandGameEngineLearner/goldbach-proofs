import Conjectures.ArxivProblems.BalancedDenseHalf.Efficiency
import Conjectures.ArxivProblems.BalancedDenseHalf.Choose
import Conjectures.ArxivProblems.BalancedDenseHalf.Routes

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

def rate (G : SimpleGraph (Fin n)) (X : Profile n) (a : ℝ) (i : Fin n) : ℝ :=
  max (1-vacant G X i/a) 0

theorem no_common (hf : G.CliqueFree 4) (hx : 0 ≤ X) {i j k : Fin n}
    (hij : G.Adj i j) (hjk : G.Adj j k) (hik : G.Adj i k) :
    mass X ≤ vacant G X i+vacant G X j+vacant G X k := by
  have hh : nb G (nb G X i) j ≤ rest G X k := by
    intro l
    by_cases hil : G.Adj i l
    · by_cases hjl : G.Adj j l
      · have hkl := (BDH.common hf (fun _ => 1) hij).free
          (show 0 < nb G (nb G (fun _ => 1) i) j k by simp [nb,hjk,hik])
          (show 0 < nb G (nb G (fun _ => 1) i) j l by simp [nb,hjl,hil])
        simp [rest,nb,hkl,hjl,hil]
      · simpa [nb,hjl] using show 0 ≤ rest G X k l from rest_nn G hx k l
    · simpa [nb,hil] using show 0 ≤ rest G X k l from rest_nn G hx k l
  have ht := (pair_mass G hx i j).trans (mass_mono hh)
  rw [mass_rest] at ht
  linarith

namespace View
variable (v : View G W X Y P R z)
include v

theorem A0 : 0 < z.A := by
  unfold State.A State.d cap
  linarith [v.s0]

theorem double_gap {i j : Fin n} (hij : G.Adj i j) :
    z.A ≤ vacant G X i+vacant G X j := by
  have hi := BDH.common v.bad.free X hij
  have hle := (nb_le G (nb_nn G v.hx i) j).trans ((nb_le G v.hx i).trans v.pivot.leX)
  have hm := (v.bad.independent_caps (nb_nn G (nb_nn G v.hx i) j) hle hi).1
  unfold State.A
  linarith [v.d,pair_mass G v.hx i j]

theorem ticket (hc : z.Central) : Ticket G (rate G X z.A) := by
  have h0 := v.A0
  have hu (i : Fin n) : rate G X z.A i ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg (vacant_nn G v.hx i) h0.le)) zero_le_one
  have he (i j : Fin n) (hij : G.Adj i j) :
      rate G X z.A i+rate G X z.A j ≤ 1 := by
    have hh : (1:ℝ) ≤ vacant G X i/z.A + vacant G X j/z.A := by
      rw [← add_div,le_div_iff₀ h0,one_mul]
      exact v.double_gap hij
    rcases le_total (1-vacant G X i/z.A) 0 with ai|ai
    · rw [show rate G X z.A i = 0 from max_eq_right ai,zero_add]
      exact hu j
    rcases le_total (1-vacant G X j/z.A) 0 with aj|aj
    · rw [show rate G X z.A j = 0 from max_eq_right aj,add_zero]
      exact hu i
    unfold rate
    rw [max_eq_left ai,max_eq_left aj]
    linarith
  refine ⟨v.bad.free,fun i => le_max_right _ _,hu,he,?_⟩
  intro i j k hij hjk hik
  have hmass : 2*z.A ≤ mass X := by
    rw [v.d]
    have ht := hc.2
    norm_num at ht
    unfold State.A State.d cap
    linarith
  have hh : (2:ℝ) ≤ vacant G X i/z.A + vacant G X j/z.A + vacant G X k/z.A := by
    rw [← add_div,← add_div,le_div_iff₀ h0]
    exact hmass.trans (no_common v.bad.free v.hx hij hjk hik)
  rcases le_total (1-vacant G X i/z.A) 0 with ai|ai
  · rw [show rate G X z.A i = 0 from max_eq_right ai,zero_add]
    exact he j k hjk
  rcases le_total (1-vacant G X j/z.A) 0 with aj|aj
  · rw [show rate G X z.A j = 0 from max_eq_right aj,add_zero]
    exact he i k hik
  rcases le_total (1-vacant G X k/z.A) 0 with ak|ak
  · rw [show rate G X z.A k = 0 from max_eq_right ak,add_zero]
    exact he i j hij
  unfold rate
  rw [max_eq_left ai,max_eq_left aj,max_eq_left ak]
  linarith

end View
end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

theorem tilt_left (hc : z.Central) (b : ℝ) :
    (z.s+b)*(z.c-b)+b^2/4 ≤ target := by
  have ha := hc.1
  have hd := hc.2
  norm_num at ha hd
  unfold State.c target
  nlinarith only [ha,hd,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd),
    sq_nonneg (3*b-(1-4*z.s))]

namespace View
variable (v : View G W X Y P R z)
include v

theorem projected : z.c-z.M/z.A ≤ mass (Y * rate G X z.A) := by
  have hh := wt_le (f := fun i => 1-z.A⁻¹*vacant G X i) (g := rate G X z.A)
    v.hy (by
      intro i _
      rw [← div_eq_inv_mul]
      exact le_max_left _ _)
  rw [wt_diff,wt_const,one_mul,wt_factor,wt_vacant,hole_symm,v.M,v.c,← div_eq_inv_mul] at hh
  exact hh

theorem retain (hc : z.Central) {b : ℝ} (hb : b = z.M/z.A) (hb' : b ≤ z.c) :
    ∃ T : Profile n, 0 ≤ T ∧ T ≤ Y ∧ mass T = z.c-b ∧ cost G T ≤ b^2/4 := by
  let U := rate G X z.A
  have hu : Ticket G U := v.ticket hc
  have h0 : 0 ≤ Y*U := mul_nonneg v.hy hu.nn
  have hle : Y*U ≤ Y := by
    intro i
    exact mul_le_of_le_one_right (v.hy i) (hu.ub i)
  have low : z.c-b ≤ mass (Y*U) := by rw [hb]; exact v.projected
  obtain ⟨t,ht,ht',he⟩ := trim h0 (sub_nonneg.mpr hb') low
  have ht0 := smul_nonneg ht h0
  have ht1 := down h0 ht'
  refine ⟨t • (Y*U),ht0,ht1.trans hle,(mass_scale _ _).trans he,?_⟩
  apply (cost_mono G ht0 ht1).trans
  have hc' := hu.bound v.hy
  have hnn : 0 ≤ fee Y U := sub_nonneg.mpr (mass_mono hle)
  have hle' : fee Y U ≤ b := by unfold fee;rw [v.c];linarith
  linarith only [hc',pow_le_pow_left₀ hnn hle' 2]

theorem exterior_lower {T : Profile n} (hle : T ≤ Y) {b : ℝ} (hm : mass T = z.c-b) :
    z.d*z.c-z.xi-(z.d+z.xi/z.D)*b ≤ cross G T W := by
  have ht := wt_upper (f := deg G W) (sub_nonneg.mpr hle) (fun i _ => v.largeDegree i)
  rw [wt_deg,cross_sub,mass_sub,hm,v.c,v.pivot.exterior,v.d,v.c,v.xi] at ht
  linarith

end View
end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

namespace View
variable (v : View G W X Y P R z)
include v

theorem tilt_test {Q : Profile n} (hq : 0 ≤ Q) (hle : Q ≤ X) (hi : Indep G Q)
    (hc : z.Central) {b : ℝ} (hb : b = z.M/z.A) (hm : z.s+b ≤ mass Q) :
    (z.s+b)*(cross G Q X-hole G Q Y) ≤
      mass Q*(z.e-z.H-target+b*(1/2-3*b/4)+z.xi/z.D*b) := by
  have hq0 := mass_nn hq
  have hcap := (v.bad.independent_caps hq (hle.trans v.pivot.leX) hi).1
  have hb0 : 0 ≤ b := hb.symm ▸ div_nonneg v.M0 v.A0.le
  have hb1 : b ≤ z.c := by
    unfold cap at hcap
    unfold State.c
    linarith
  obtain ⟨T,ht,hty,htm,htc⟩ := v.retain hc hb hb1
  obtain ⟨t,ht0,ht1,hte⟩ := trim hq (add_nonneg v.s0.le hb0) hm
  let L := t • Q+T
  have hu := smul_nonneg ht0 hq
  have hl : 0 ≤ L := add_nonneg hu ht
  have hw : L ≤ W := (add_le_add ((down hq ht1).trans hle) hty).trans_eq v.all
  have hlm : mass L = 1/2 := by
    rw [mass_add,mass_scale,hte,htm,State.c];ring
  have hlc : cost G L ≤ (z.s+b)*(z.c-b)+b^2/4 := by
    have hh := (cross_bound G hu ht).2
    rw [mass_scale,hte,htm] at hh
    rw [cost_add,(hi.scale t).zero]
    linarith
  have hf := v.bad.fail L (W-L) hl (sub_nonneg.mpr hw) (add_sub_cancel L W)
    hlm (hlc.trans (tilt_left hc b))
  have hh := difference G W L
  rw [v.E,show cross G L W = t*cross G Q W + cross G T W by rw [cross_add,cross_scale],
    v.revenue,State.E] at hh
  have hcross := v.exterior_lower hty htm
  have hk : z.d = 1/2+z.s := rfl
  have hs : t*(cross G Q X-hole G Q Y) ≤ z.e-z.H-target+b*(1/2-3*b/4)+z.xi/z.D*b := by
    linarith only [congrArg (fun a => a*z.c) hte,congrArg (fun a => a*b) hk,hcross,hf,hlc,hh]
  rw [← hte,mul_comm t,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hq0

theorem tilt_bound {Q : Profile n} (hq : 0 ≤ Q) (hle : Q ≤ X) (hi : Indep G Q)
    (hc : z.Central) (hm : z.s+z.M/z.A ≤ mass Q) :
    z.sf*(cross G Q X-hole G Q Y) ≤ mass Q*z.lead := by
  have ha := v.A0
  have hd := v.D0
  have hh := v.tilt_test hq hle hi hc rfl hm
  have hs : z.sf = z.A^2*z.D*(z.s+z.M/z.A) := by
    unfold State.sf
    field_simp
  have ht : z.lead = z.A^2*z.D*
      (z.e-z.H-target+z.M/z.A*(1/2-3*(z.M/z.A)/4)+z.xi/z.D*(z.M/z.A)) := by
    unfold State.lead
    field_simp
  rw [hs,ht,mul_assoc (z.A^2*z.D),mul_left_comm (mass Q)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem tiltP (hc : z.Central) :
    z.Meets 453347182355485940514816 ∨ z.Meets 604462909807314587353088 := by
  rcases le_total ((z.p-z.s)*z.A) z.M with hm|hm
  · exact Or.inr (State.plainPRows (by linarith))
  have hh : z.s+z.M/z.A ≤ mass P := by
    rw [v.p,add_comm,← le_sub_iff_add_le,div_le_iff₀ v.A0];exact hm
  have ht := v.tilt_bound v.hp v.psub v.indep hc hh
  rw [v.S,v.m,v.p] at ht
  exact Or.inl (State.tiltedPRows (by linarith) (by linarith))


end View
end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

namespace View
variable (v : View G W X Y P R z)
include v

theorem sf_pos : 0 < z.sf := by
  unfold State.sf
  exact mul_pos (mul_pos (add_pos_of_pos_of_nonneg (mul_pos v.s0 v.A0) v.M0) v.A0) v.D0

theorem tilt_set (hp : 0 < z.p) (hh : z.M*z.p ≤ (z.S-z.s*z.p)*z.A) :
    ∃ Q : Profile n, 0 ≤ Q ∧ Q ≤ R ∧ Indep G Q ∧ mass Q*z.p = z.S ∧
      z.s+z.M/z.A ≤ mass Q := by
  obtain ⟨i,hi,hm⟩ := best (show 0 < mass P from v.p.symm ▸ hp) (deg G X)
  have h1 := wt_upper v.hp hm
  rw [wt_deg,v.S,v.p,← v.inside_parts i hi] at h1
  have hS : 0 ≤ z.S := v.S ▸ (cross_bound G v.hp v.hx).1
  have h2 : z.S/z.p ≤ mass (nb G R i) := by rw [mass_nb,div_le_iff₀ hp];exact h1
  have h3 := nb_nn G v.hr i
  obtain ⟨a,ha,hb,he⟩ := trim h3 (div_nonneg hS hp.le) h2
  have hsub := (down h3 hb).trans (nb_le G v.hr i)
  have ht := (v.tri.neighbor (hi.trans_le (v.psub i))).sub h3 (nb_mono G v.rsub i)
  refine ⟨a • nb G R i,smul_nonneg ha h3,hsub,ht.scale a,?_,?_⟩
  · rw [mass_scale,he,div_mul_cancel₀ _ hp.ne']
  · rw [mass_scale,he,le_div_iff₀ hp,add_mul,add_comm,← le_sub_iff_add_le,
      div_mul_eq_mul_div,div_le_iff₀ v.A0]
    exact hh

theorem tilt_cross {Q : Profile n} (hq : 0 ≤ Q) (hr : Q ≤ R) (hi : Indep G Q)
    (hc : z.Central) (hm : z.s+z.M/z.A ≤ mass Q) :
    (z.sf*z.s)*cross G Q X ≤ mass Q*(z.lead*z.s+z.sf*z.K) := by
  have hs := v.tilt_bound hq (hr.trans v.rsub) hi hc hm
  have he := v.eligible hq (hr.trans v.rsub) hi
    ((le_add_of_nonneg_right (div_nonneg v.M0 v.A0.le)).trans hm)
  linarith only [mul_le_mul_of_nonneg_left hs v.s0.le,mul_le_mul_of_nonneg_left he v.sf_pos.le]

theorem three_tangents {Q : Profile n} (hq : 0 ≤ Q) (hr : Q ≤ R) (u a b : ℝ) :
    0 ≤ z.W-2*u*z.S+u^2*z.p-2*b*z.B+a^2*mass Q+b^2*(z.r-mass Q)
      +2*(b-a)*cross G Q X := by
  have ht := v.moment2
  have hu := tangent_bound v.hp (deg G X) u
  have ha := tangent_bound hq (deg G X) a
  have hb := tangent_bound (sub_nonneg.mpr hr) (deg G X) b
  simp only [State.tangent,wt_deg,cross_sub,wt_sub,mass_sub,v.r,v.B,v.p,v.S] at hu ha hb
  nth_rw 1 [← v.total] at ht
  rw [wt_add] at ht
  linarith only [hu,ha,hb,ht]


end View
end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

namespace View
variable (v : View G W X Y P R z)
include v

theorem tilted (hc : z.Central) (hh : z.M*z.p ≤ (z.S-z.s*z.p)*z.A)
    (u a b : ℝ) (hab : a ≤ b) : 0 ≤ z.tilted u a b := by
  rcases v.p0.eq_or_lt with hp|hp
  · have hx := mass_zero v.hp (v.p.trans hp.symm)
    have hz : z.S = 0 := by rw [← v.S,hx];simp [cross]
    simp [State.tilted,hz,← hp]
  obtain ⟨Q,hq,hr,hi,he,hm⟩ := v.tilt_set hp hh
  have ht := v.three_tangents hq hr u a b
  have hu := mul_nonneg (mul_nonneg hp.le (mul_nonneg v.sf_pos.le v.s0.le)) ht
  have hn : 0 ≤ 2*(b-a)*z.p := mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) hp.le
  have hv := mul_le_mul_of_nonneg_left (v.tilt_cross hq hr hi hc hm) hn
  unfold State.tilted
  rw [← he] at hu ⊢
  linarith only [hu,hv]

theorem tiltD (hc : z.Central) :
    z.Meets 56668397794435742564352 ∨ z.Meets 75557863725914323419136 := by
  rcases le_total ((z.S-z.s*z.p)*z.A) (z.M*z.p) with hm|hm
  · exact Or.inr (State.plainDRows (by linarith))
  exact Or.inl (State.tiltedDRows (sub_nonneg.mpr hm)
    (fun u a w hw => v.tilted hc hm u a _ (le_add_of_nonneg_right hw)))

theorem extra (hp : z.p ≤ z.s) : z.Meets 1688849860263936 ∨ z.Meets 36028797018963968 := by
  rcases le_total ((z.s-z.p)*cap) (2*z.X) with h|h
  · exact Or.inl (State.extraDRows (sub_nonneg.mpr h) (v.sharpP hp h))
  · exact Or.inr (State.otherDRows (sub_nonneg.mpr h))

theorem strong (hs : 125 ≤ 1000*z.s) :
    z.Meets 2361183241434822606848 ∧
    (z.Meets 5902958103587056517120 ∨ z.Meets 9444732965739290427392) := by
  refine ⟨State.regRows (sub_nonneg.mpr (v.hsmall (by linarith))),?_⟩
  rcases le_total (z.s*cap) z.e with h|h
  · exact Or.inl (State.strongRows (sub_nonneg.mpr h) (v.short h))
  · exact Or.inr (State.weakRows (by linarith))


end View
end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

namespace View
variable (v : View G W X Y P R z)
include v

theorem refute (hr : z.Ranges) (ho : Orientation z) : False := by
  apply State.noConditions (z := z)
  refine ⟨hr,v.within,v.zone,v.common,v.zones44,v.zones43,?_⟩
  rcases lt_or_ge z.K 0 with hk|hk
  · left
    have hp := v.p_lt_neg hk
    refine ⟨v.negative hk,v.small hp.le,?_⟩
    rcases ho with ⟨_,ht⟩|⟨hh,_⟩
    · exact ht
    · exact False.elim (lt_asymm hp hh)
  right
  refine ⟨v.nonnegative hk,?_⟩
  rcases ho with ⟨hp,ht⟩|⟨hp,hh⟩
  · exact Or.inl ⟨v.small hp,ht,hp,v.extra hp,v.tiltD⟩
  right
  refine ⟨v.big hp.le,v.strong,?_⟩
  exact hh.imp_right (fun h => ⟨h,v.tiltP⟩)

end View
end Small

theorem fractional (hW : 0 ≤ W) (hw : mass W = 1) (hg : G.CliqueFree 4) :
    Fractional G W := by
  refine fractional_of_good hW hw hg ?_
  intro h
  obtain ⟨X,Y,P,R,z,v⟩ := Small.view h
  obtain ⟨z',v',hr,ho⟩ := v.choose
  exact v'.refute hr ho

theorem bisection (hn : 0 < n) (hg : G.CliqueFree 4) :
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ target*n^2+(n:ℝ) ∧
      (innerEdges G Aᶜ : ℝ) ≤ target*n^2+(n:ℝ) :=
  round_half (fractional uniform_nn (uniform_unit hn) hg)

theorem asymptotic (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree 4 → ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ (target+ε)*n^2 ∧
      (innerEdges G Aᶜ : ℝ) ≤ (target+ε)*n^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro m hm H hf
  have hm' : 1/ε < (m:ℝ) := hN.trans_le (by exact_mod_cast hm)
  have hpos : (0:ℝ) < m := (one_div_pos.mpr he).trans hm'
  obtain ⟨A,hs,h₁,h₂⟩ := bisection (by exact_mod_cast hpos) hf
  have hlt := (div_lt_iff₀ he).mp hm'
  have hub : target*(m:ℝ)^2+m ≤ (target+ε)*m^2 := by
    linarith only [mul_le_mul_of_nonneg_left hlt.le hpos.le]
  exact ⟨A,hs,h₁.trans hub,h₂.trans hub⟩

end

end BDH
