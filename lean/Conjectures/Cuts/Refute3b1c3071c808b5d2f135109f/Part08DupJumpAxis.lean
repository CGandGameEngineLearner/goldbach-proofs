import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part06DupMixGap
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part07DupTable

/- DupJumpAxis -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupJump

def Axis (f : X4 → ℝ) (d : X4) : Prop := ∀ r s t : ℝ,
  rel (f (base s t + r • d) + r) = rel (s + 2*r - max |s| |t|)

lemma axisU (A : DupGrid) : Axis A.U (ray 1 0) := by
  intro r s t
  rw [base_ray,mul_one,mul_zero,A.axisU]

lemma axisV (A : DupGrid) : Axis A.V (ray 0 1) := by
  intro r s t
  rw [base_ray,mul_one,mul_zero,A.axisV]

lemma small : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

lemma small_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin

lemma twice_small {a : ℝ} (ha : 0 < a) : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*r < a :=
  ((tendsto_const_nhds (x := (2 : ℝ))).mul small).eventually_lt_const (by simpa using ha)

variable {f J : X4 → ℝ} {d : X4} {s t u v : ℝ}

lemma Axis.front (h : Axis f d) (hs : |t| < s) (j : Jet f (base s t) J) :
    f (base s t) = 0 ∧ J d = 1 := by
  have step : ∀ᶠ r : ℝ in 𝓝[>] 0, f (base s t + r • d) = r := by
    filter_upwards [small_pos] with r hr
    have eq := h r s t
    rw [abs_of_nonneg ((abs_nonneg _).trans hs.le),max_eq_left hs.le,
      rel_of_nonneg (show 0 ≤ s+2*r-s by linarith only [hr])] at eq
    rcases le_total 0 (f (base s t + r • d)+r) with k|k
    · rw [rel_of_nonneg k] at eq
      linarith only [eq]
    · rw [rel_of_nonpos k] at eq
      linarith only [eq,hr]
  have hz := tendsto_nhds_unique (j.tendsto d) (small.congr' (step.mono fun _ e => e.symm))
  obtain ⟨r,hr,he,hj⟩ := (small_pos.and (step.and (j d))).exists
  rw [hz,zero_add,he] at hj
  exact ⟨hz,mul_left_cancel₀ hr.ne' (hj.symm.trans (mul_one r).symm)⟩

lemma Axis.side (h : Axis f d) (hs : s < max |s| |t|) (j : Jet f (base s t) J) :
    f (base s t) ≤ 0 ∧ (f (base s t) = 0 → J d ≤ -1) := by
  have eq := h 0 s t
  rw [zero_smul,add_zero,add_zero,mul_zero,add_zero,rel_of_nonpos (sub_nonpos.mpr hs.le)] at eq
  refine ⟨(le_rel _).trans_eq eq,?_⟩
  intro hz
  obtain ⟨r,hr,he,hj⟩ := (small_pos.and ((twice_small (sub_pos.mpr hs)).and (j d))).exists
  have q := h r s t
  rw [rel_of_nonpos (show s+2*r-max |s| |t| ≤ 0 by linarith only [he]),hj,hz,zero_add] at q
  have hl := (le_rel _).trans_eq q
  apply le_of_mul_le_mul_left _ hr
  linarith only [hl]

lemma Pack.diagonal (p : Pack f s t u v) (h : Axis f d) (he : ∀ x, f (-x) = f x)
    (hs : |t| < s) (hv : |u| < v) :
    f (base s t) = 0 ∧ f (base u v) ≤ 0 ∧ (f (base u v) = 0 → 2 ≤ p.Q d) := by
  have h₁ : u < max |u| |v| :=
    lt_of_lt_of_le ((le_abs_self u).trans_lt (hv.trans_le (le_abs_self v))) (le_max_right _ _)
  have h₂ : -u < max |-u| |-v| := by
    rw [abs_neg,abs_neg]
    exact lt_of_lt_of_le ((neg_le_abs u).trans_lt (hv.trans_le (le_abs_self v))) (le_max_right _ _)
  obtain ⟨h₀,hd⟩ := h.front hs p.front.pos
  obtain ⟨hn,hb⟩ := h.side h₁ p.side.pos
  have j := p.side.neg
  rw [base_neg] at j
  refine ⟨h₀,hn,fun hz => ?_⟩
  have hp := (h.side h₂ j).2 (by rw [← base_neg,he,hz])
  have hk := hb hz
  have e : p.P d = 0 := by rw [p.core.of_even he,LinearMap.zero_apply]
  linarith only [hd,hk,hp,e]

end MaxFive.DupJump
end
end

/- DupJumpHorizontal -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupJump

variable {s t : ℝ} {K : X4 → ℝ} {L : Form X4}

lemma flat {f : X4 → ℝ} {d : X4} (hs : |s| ≠ |t|) (he : ∀ x, K (-x) = K x)
    (hj : Jet f (base s t) (fun x => K x + L x))
    (h : ∀ r : ℝ, 2*|r| < |s+t| → 2*|r| < |s-t| →
      f (base s t + r • d) = max |s| |t|) : L d = 0 := by
  have hp : 0 < |s+t| := abs_pos.mpr (fun e => hs (by rw [eq_neg_of_add_eq_zero_left e,abs_neg]))
  have hm : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr (fun e => hs (e ▸ rfl)))
  obtain ⟨r,hr,hp',hm',e,e'⟩ := (small_pos.and ((twice_small hp).and
    ((twice_small hm).and ((hj d).and (hj (-d)))))).exists
  have q := h r (by rw [abs_of_pos hr]; exact hp') (by rw [abs_of_pos hr]; exact hm')
  have q' := h (-r) (by rw [abs_neg,abs_of_pos hr]; exact hp')
    (by rw [abs_neg,abs_of_pos hr]; exact hm')
  rw [q] at e
  simp only [smul_neg,← neg_smul,q',he,map_neg] at e'
  have hd := mul_left_cancel₀ hr.ne' (add_left_cancel (e.symm.trans e'))
  linarith only [hd]

lemma stable (A : DupGrid) (hs : |s| ≠ |t|) (he : ∀ x, K (-x) = K x)
    (hj : Jet A.H (base s t) (fun x => K x + L x)) (a b : ℝ) : L (ray a b) = 0 := by
  have u : L (ray 1 0) = 0 := by
    refine flat hs he hj ?_
    intro r hp hm
    rw [base_ray,mul_one,mul_zero,A.offU r s t hp hm]
  have v : L (ray 0 1) = 0 := by
    refine flat hs he hj ?_
    intro r hp hm
    rw [base_ray,mul_one,mul_zero,A.offV r s t hp hm]
  rw [ray_expand,map_add,map_smul,map_smul,u,v,smul_zero,smul_zero,add_zero]

namespace Group
variable {A : DupGrid} (g : Group A)

lemma hs_ne : |g.s| ≠ |g.t| := (g.hs.trans_le (le_abs_self g.s)).ne'

lemma hv_ne : |g.u| ≠ |g.v| := (g.hv.trans_le (le_abs_self g.v)).ne

lemma H_front (a b : ℝ) : g.H.P (ray a b) + g.H.Q (ray a b) = 0 := by
  have j : Jet A.H (base g.s g.t) (fun x => g.H.K x + (g.H.P + g.H.Q) x) := by
    simpa only [LinearMap.add_apply,add_assoc] using g.H.front.pos
  exact stable A g.hs_ne g.H.core.even j a b

lemma H_back (a b : ℝ) : g.H.P (ray a b) - g.H.Q (ray a b) = 0 := by
  have j : Jet A.H (base (-g.s) (-g.t)) (fun x => g.H.K x + (g.H.P - g.H.Q) x) := by
    simpa only [base_neg,LinearMap.sub_apply,add_sub_assoc] using g.H.front.neg
  exact stable A (by simpa only [abs_neg] using g.hs_ne) g.H.core.even j a b

lemma H_side (a b : ℝ) : g.H.P (ray a b) + g.H.R (ray a b) = 0 := by
  have j : Jet A.H (base g.u g.v) (fun x => g.H.K x + (g.H.P + g.H.R) x) := by
    simpa only [LinearMap.add_apply,add_assoc] using g.H.side.pos
  exact stable A g.hv_ne g.H.core.even j a b

end Group
end MaxFive.DupJump
end
end

/- DupJumpPeak -/
section
noncomputable section
namespace MaxFive.DupJump

def high (x : X4) := x 2 + 2*max (x 0) (x 1)
def peak (x : X4) := max (max (high x) (-x 2)) |x 3|

lemma high_jet (s t : ℝ) : Jet high (base s t) high :=
  (Jet.lin (coord 2)).add (((Jet.lin (coord 0)).max_eq (Jet.lin (coord 1)) rfl).mul 2)

lemma peak_front {s t : ℝ} (hs : |t| < s) : Jet peak (base s t) high := by
  have hp := (abs_nonneg t).trans_lt hs
  obtain ⟨J,hJ,_⟩ := (Shallow.ridge (coord 3)).jet (base s t)
  have h : -s < high (base s t) := by
    simp [high,base]
    linarith only [hp]
  refine ((high_jet s t).max_left (Jet.lin (coord 2)).neg h).max_left hJ ?_
  change |t| < max (high (base s t)) (-s)
  exact lt_of_lt_of_le (by simpa [high,base] using hs) (le_max_left _ _)

lemma peak_back {s t : ℝ} (hs : |t| < s) :
    Jet peak (-base s t) (fun x => -x 2) := by
  rw [base_neg]
  have hp := (abs_nonneg t).trans_lt hs
  obtain ⟨J,hJ,_⟩ := (Shallow.ridge (coord 3)).jet (base (-s) (-t))
  have h : high (base (-s) (-t)) < -(-s) := by
    simp [high,base]
    linarith only [hp]
  refine ((high_jet (-s) (-t)).max_right (Jet.lin (coord 2)).neg h).max_left hJ ?_
  change |-t| < max (high (base (-s) (-t))) (-(-s))
  exact lt_of_lt_of_le (by simpa using hs) (le_max_right _ _)

lemma peak_side {u v : ℝ} (hv : |u| < v) : Jet peak (base u v) (fun x => x 3) := by
  have hp := (abs_nonneg u).trans_lt hv
  have hm : ∃ J, Jet (fun x => max (high x) (-x 2)) (base u v) J := by
    have j : Jet (fun x => -x 2) (base u v) (fun x => -x 2) := (Jet.lin (coord 2)).neg
    rcases lt_trichotomy (high (base u v)) (-u) with h|h|h
    · exact ⟨_,(high_jet u v).max_right j h⟩
    · exact ⟨_,(high_jet u v).max_eq j h⟩
    · exact ⟨_,(high_jet u v).max_left j h⟩
  obtain ⟨J,hJ⟩ := hm
  have j : Jet (fun x => |x 3|) (base u v) (fun x => x 3) :=
    (Jet.lin (coord 3)).abs_of_pos hp
  refine hJ.max_right j ?_
  change max (high (base u v)) (-u) < |v|
  rw [abs_of_pos hp]
  exact max_lt (by simpa [high,base] using (le_abs_self u).trans_lt hv)
    ((neg_le_abs u).trans_lt hv)

lemma peak_eq (A : DupGrid) :
    peak = (fun x => A.H x + rel (A.U x + x 0) + rel (A.V x + x 1)) := by
  funext x
  have e : ![x 0,x 1,x 2,x 3] = x := by ext i; fin_cases i <;> rfl
  have h := A.eq (x 0) (x 1) (x 2) (x 3)
  rw [e] at h
  exact h

lemma slopes (A : DupGrid) {z : X4} (h₀ : z 0 = 0) (h₁ : z 1 = 0)
    {T H U V : X4 → ℝ} (jt : Jet peak z T) (jh : Jet A.H z H)
    (ju : Jet A.U z U) (jv : Jet A.V z V) (x : X4) :
    T x = H x + relJet (A.U z) (U x + x 0) + relJet (A.V z) (V x + x 1) := by
  rw [peak_eq A] at jt
  have j := (jh.add (ju.add (Jet.lin (coord 0))).rectify).add
    (jv.add (Jet.lin (coord 1))).rectify
  have h := congrFun (jt.unique j) x
  change T x = H x + relJet (A.U z + z 0) (U x + x 0) +
    relJet (A.V z + z 1) (V x + x 1) at h
  rw [h₀,h₁,add_zero,add_zero] at h
  exact h

end MaxFive.DupJump
end
end

/- DupJumpLaws -/
section
noncomputable section
namespace MaxFive.DupJump.Group

variable {A : DupGrid} (g : Group A)

def L : Form X4 := coord 0 - g.U.Q
def N : Form X4 := coord 1 - g.V.Q
def C (x : X4) : ℝ := -g.H.K x

lemma C_even (x : X4) : g.C (-x) = g.C x := by
  rw [C,C,g.H.core.even]

lemma diagU : A.U (base g.s g.t) = 0 ∧ A.U (base g.u g.v) ≤ 0 ∧
    (A.U (base g.u g.v) = 0 → 2 ≤ g.U.Q (ray 1 0)) :=
  g.U.diagonal (axisU A) A.evU g.hs g.hv

lemma diagV : A.V (base g.s g.t) = 0 ∧ A.V (base g.u g.v) ≤ 0 ∧
    (A.V (base g.u g.v) = 0 → 2 ≤ g.V.Q (ray 0 1)) :=
  g.V.diagonal (axisV A) A.evV g.hs g.hv

lemma front (a b : ℝ) :
    rel (g.U.K (ray a b) - g.L (ray a b) + 2*a) +
    rel (g.V.K (ray a b) - g.N (ray a b) + 2*b) = g.C (ray a b) + 2*max a b := by
  have e := slopes A (z := base g.s g.t) rfl rfl (peak_front g.hs)
    g.H.front.pos g.U.front.pos g.V.front.pos (ray a b)
  simp only [g.diagU.1,g.diagV.1,relJet_zero,g.U.core.of_even A.evU,g.V.core.of_even A.evV,
    LinearMap.zero_apply,add_zero,add_assoc (g.H.K _) (g.H.P _),g.H_front] at e
  have f : high (ray a b) = 2*max a b := zero_add _
  have eq (x y z : ℝ) : x - (z-y) + 2*z = x+y+z := by ring
  rw [f] at e
  change rel (g.U.K (ray a b) - (a-g.U.Q (ray a b)) + 2*a) +
    rel (g.V.K (ray a b) - (b-g.V.Q (ray a b)) + 2*b) = -g.H.K (ray a b) + _
  rw [eq,eq]
  change 2*max a b = g.H.K (ray a b) + rel (g.U.K (ray a b) + g.U.Q (ray a b) + a) +
    rel (g.V.K (ray a b) + g.V.Q (ray a b) + b) at e
  linarith only [e]

lemma back (a b : ℝ) : rel (g.U.K (ray a b) + g.L (ray a b)) +
    rel (g.V.K (ray a b) + g.N (ray a b)) = g.C (ray a b) := by
  have e := slopes A (z := -base g.s g.t) (by simp [base]) (by simp [base]) (peak_back g.hs)
    g.H.front.neg g.U.front.neg g.V.front.neg (ray a b)
  simp only [A.evU,A.evV,g.diagU.1,g.diagV.1,relJet_zero,g.U.core.of_even A.evU,
    g.V.core.of_even A.evV,LinearMap.zero_apply,add_zero,add_sub_assoc (g.H.K _),g.H_back] at e
  change -0 = g.H.K (ray a b) + rel (g.U.K (ray a b) - g.U.Q (ray a b) + a) +
    rel (g.V.K (ray a b) - g.V.Q (ray a b) + b) at e
  change rel (g.U.K (ray a b) + (a-g.U.Q (ray a b))) +
    rel (g.V.K (ray a b) + (b-g.V.Q (ray a b))) = -g.H.K (ray a b)
  have eq (x y z : ℝ) : x+(z-y) = x-y+z := by ring
  rw [eq,eq]
  linarith only [e]

lemma C_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < g.C (ray a b) := by
  have e := g.front (-a) (-b)
  rw [← ray_neg,g.C_even] at e
  have h := (add_nonneg (rel_nonneg _) (rel_nonneg _)).trans_eq e
  linarith only [h,max_lt (neg_neg_of_pos ha) (neg_neg_of_pos hb)]

lemma pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Match a b (g.U.K (ray a b)) (g.V.K (ray a b)) (g.L (ray a b)) (g.N (ray a b))
      (g.C (ray a b)) := by
  refine ⟨ha,hb,g.C_pos ha hb,?_,g.back a b,g.front a b⟩
  have e := g.back (-a) (-b)
  rw [← ray_neg,g.U.core.even,g.V.core.even,g.C_even,map_neg,map_neg] at e
  simpa only [sub_eq_add_neg] using e

lemma other (a b : ℝ) :
    relJet (A.U (base g.u g.v)) (g.U.K (ray a b) + (g.U.R (ray a b) + a)) +
    relJet (A.V (base g.u g.v)) (g.V.K (ray a b) + (g.V.R (ray a b) + b)) =
      g.C (ray a b) := by
  have e := slopes A (z := base g.u g.v) rfl rfl (peak_side g.hv)
    g.H.side.pos g.U.side.pos g.V.side.pos (ray a b)
  simp only [g.U.core.of_even A.evU,g.V.core.of_even A.evV,
    LinearMap.zero_apply,add_zero,add_assoc (g.H.K _) (g.H.P _),g.H_side] at e
  change 0 = g.H.K (ray a b) +
    relJet (A.U (base g.u g.v)) (g.U.K (ray a b) + g.U.R (ray a b) + a) +
    relJet (A.V (base g.u g.v)) (g.V.K (ray a b) + g.V.R (ray a b) + b) at e
  rw [← add_assoc (g.U.K _),← add_assoc (g.V.K _),C]
  linarith only [e]

end MaxFive.DupJump.Group
end
end

/- DupJump -/
section
noncomputable section
namespace MaxFive
namespace DupJump

lemma recover_value {z d c : ℝ} (hz : z ≤ 0) (hc : 0 < c) (h : relJet z d = c) :
    d = c := by
  rcases lt_or_eq_of_le hz with hz|rfl
  · rw [relJet_neg hz] at h
    exact (hc.ne h).elim
  rw [relJet_zero] at h
  rcases le_total 0 d with hd|hd
  · exact (rel_of_nonneg hd).symm.trans h
  · rw [rel_of_nonpos hd] at h
    exact (hc.ne h).elim

lemma average {z d e c : ℝ} (hz : z ≤ 0) (hc : 0 < c)
    (h : relJet z (d+e) = c) (k : relJet z (d-e) = c) : d = c := by
  linarith only [recover_value hz hc h,recover_value hz hc k]

namespace Group
variable {A : DupGrid} (g : Group A)

lemma other_rev (a b : ℝ) :
    relJet (A.U (base g.u g.v)) (g.U.K (ray a b) - (g.U.R (ray a b) + a)) +
    relJet (A.V (base g.u g.v)) (g.V.K (ray a b) - (g.V.R (ray a b) + b)) =
      g.C (ray a b) := by
  have e := g.other (-a) (-b)
  rw [← ray_neg,g.U.core.even,g.V.core.even,g.C_even,map_neg,map_neg] at e
  simpa only [sub_eq_add_neg,neg_add] using e

lemma offU (hl : 0 ≤ g.L (ray 1 0)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    g.V.K (ray a b) = g.C (ray a b) := by
  have hn : A.U (base g.u g.v) < 0 := by
    refine lt_of_le_of_ne g.diagU.2.1 ?_
    intro hz
    change 0 ≤ 1 - g.U.Q (ray 1 0) at hl
    linarith only [hl,g.diagU.2.2 hz]
  have hp := g.other a b
  have hm := g.other_rev a b
  rw [relJet_neg hn,zero_add] at hp hm
  exact average g.diagV.2.1 (g.C_pos ha hb) hp hm

lemma offV (hn : 0 ≤ g.N (ray 0 1)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    g.U.K (ray a b) = g.C (ray a b) := by
  have hl : A.V (base g.u g.v) < 0 := by
    refine lt_of_le_of_ne g.diagV.2.1 ?_
    intro hz
    change 0 ≤ 1 - g.V.Q (ray 0 1) at hn
    linarith only [hn,g.diagV.2.2 hz]
  have hp := g.other a b
  have hm := g.other_rev a b
  rw [relJet_neg hl,add_zero] at hp hm
  exact average g.diagU.2.1 (g.C_pos ha hb) hp hm

end Group
end DupJump

theorem DupGrid.impossible (A : DupGrid) : False := by
  obtain ⟨g⟩ := DupJump.collect A
  exact DupJump.conflict g.U.K g.V.K g.C g.L g.N g.U.core.shallow.cont g.pair g.offU g.offV

end MaxFive
end
end

/- DupEqualPair -/
section
noncomputable section
namespace MaxFive

theorem DupAxis.Frame.both_coord_impossible {m : Single} (f : DupAxis.Frame m)
    (hu : f.U.Coord) (hv : f.V.CoordRev) : False := by
  obtain ⟨h₁,h₂⟩ := f.coord_rigid_both hu hv
  exact (f.gridOf hu hv h₁ h₂).impossible

namespace DupEqual

def transverse := exchange.comp axisLin

theorem transverse_apply (v s t : ℝ) : transverse ![v,s,t] = ![0,v,s,t] := rfl

/-- The equal axis and the positive coordinate axis meet along a repeated vertex. -/
structure Corner where
  U : Domain → ℝ
  V : Domain → ℝ
  shU : Shallow U
  shV : Shallow V
  evU : ∀ z, U (-z) = U z
  shPos : Shallow (fun x => rel (U (transverse x)))
  hz : ∀ s t : ℝ, U ![0,0,s,t] = |s|-|t|
  vAxis : ∀ s t v : ℝ, rel (V ![0,v,s,t] + v) = rel (s + 2*v - max |s| |t|)
  odd : ∀ u v s t : ℝ, max (max (s + 2*u + 2*rel v) (-s)) |t| -
    max (max (-s - 2*u + 2*rel (-v)) s) |t| =
    u + v + psi (U ![u,v,s,t]) u + psi (V ![u,v,s,t]) v

def Corner.K (A : Corner) (x : DupEqual.Slice) := A.U (transverse x)
theorem Corner.K_apply (A : Corner) (v s t : ℝ) : A.K ![v,s,t] = A.U ![0,v,s,t] := rfl
theorem Corner.K_even (A : Corner) (x : DupEqual.Slice) : A.K (-x) = A.K x := by
  rw [K,K,map_neg,A.evU]
theorem Corner.shK (A : Corner) : Shallow A.K := A.shU.comp transverse

end DupEqual

namespace DupAxis.Frame

open DupEqual
variable {m : Single} (f : Frame m)

def cornerOf (hu : f.U.Equal) (hv : f.V.Coord) : Corner := by
  obtain ⟨hp,ha,he⟩ := f.equal_formula hu
  have hq : f.U.q = 1 := hu.2.symm.trans hp
  obtain ⟨hvq,hs,hb⟩ := f.coord_rigid hv (by rw [hp,abs_one])
  have haxis : ∀ s t v : ℝ,
      rel (m.v.E (f.x s t 0 v) + v) = rel (s + 2*v - max |s| |t|) := by
    refine (dup_coord_plateau (m.v.E_shallow.comp f.mapV)
      (fun z => by rw [map_neg,m.v.E_even]) ?_).2
    intro s t v
    rw [f.mapV_apply]
    simpa only [hv.1,hvq,hb,zero_mul,one_mul] using f.oddV s t v
  have hsh : Shallow (fun z => rel (m.u.E (f.mapV z))) := by
    have hD := shMaxAbs (LinearMap.proj 1 : Form DupEqual.Slice) (LinearMap.proj 2)
    convert (hD.sub (m.sh.comp f.mapV)).mul m.u.s using 1
    funext z
    rw [← trip z]
    change rel (m.u.E (f.x (z 1) (z 2) 0 (z 0))) = m.u.s *
      (max |z 1| |z 2| - m.R (f.x (z 1) (z 2) 0 (z 0)))
    have h := m.eq (f.x (z 1) (z 2) 0 (z 0))
    rw [f.peak,Gate.val,Gate.val,m.u.g_eq,m.v.g_eq,f.hu,f.hv,hs,hv.1,hvq] at h
    simp only [mul_zero,add_zero,zero_mul,one_mul,zero_add,coord_value,haxis] at h
    rcases m.u.sign with h'|h' <;> rw [h'] at h ⊢ <;> linarith only [h]
  refine ⟨fun z => m.u.E (f.xLin z), fun z => m.v.E (f.xLin z),
    m.u.E_shallow.comp f.xLin, m.v.E_shallow.comp f.xLin,fun z => by rw [map_neg,m.u.E_even],
    hsh,?_,haxis,?_⟩
  · intro s t
    rw [f.xLin_apply,he,add_zero]
  · intro u v s t
    have h := m.odd_eq (f.x s t u v)
    rw [f.peak,f.peak_neg,f.hu,f.hv,f.hc,hp,hq,hv.1,hvq,ha,hb] at h
    simp only [one_mul,zero_mul,add_zero] at h
    rw [f.xLin_apply]
    have h₁ : max u (u+v) = u + rel v := by rw [rel,← max_add_add_left,add_zero]
    have h₂ : min u (u+v) = u - rel (-v) := by
      rw [sub_eq_add_neg,← min_zero_rel,← min_add_add_left,add_zero]
    rw [h₁,h₂,show s + 2*(u+rel v) = s + 2*u + 2*rel v by ring,
      show -s - 2*(u-rel (-v)) = -s-2*u+2*rel (-v) by ring] at h
    exact h

end DupAxis.Frame
end MaxFive
end
end

/- DupEqualDiagonal -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive

/-- A shallow hinge and its shallow input determine an actual linear input
    whenever opposite directions give opposite nonzero values. -/
theorem Shallow.hinge_linear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {D : Y → ℝ} (hs : Shallow D)
    (hj : Shallow (fun x => rel (D x))) {y : Y} (hy : D y = 1) (hy' : D (-y) = -1) :
    ∃ L : Form Y, ∀ x, D x = L x := by
  have hA : Shallow (fun x => |D x|) := by
    convert (hj.mul 2).sub hs using 1
    funext x
    rw [rel_abs]
    ring
  obtain ⟨p,hp⟩ := hs.odd
  obtain ⟨q,hq⟩ := hA.odd
  have py : p y = 2 := by rw [← hp,hy,hy']; norm_num
  have qy : q y = 0 := by rw [← hq,hy,hy']; norm_num
  have hv (x : Y) : |D x| = |D (-x)| := by
    let z := x - (p x/2) • y
    have hz : p z = 0 := by simp [z,py]
    have he : D z = D (-z) := sub_eq_zero.mp ((hp z).trans hz)
    have eq := hq z
    rw [he,sub_self] at eq
    simp only [z,map_sub,map_smul,qy,smul_zero,sub_zero] at eq
    exact sub_eq_zero.mp ((hq x).trans eq.symm)
  refine ⟨(1/2:ℝ) • p, fun x => ?_⟩
  have hn : p ≠ 0 := by intro h; rw [h,LinearMap.zero_apply] at py; norm_num at py
  by_contra he
  have hf : Continuous (fun x => |D x - (1/2:ℝ) * p x|) :=
    (hs.cont.sub (continuous_const.mul p.continuous_of_finiteDimensional)).abs
  obtain ⟨z,hz,hd⟩ := positive_off_kernel hf hn (x := x) (abs_pos.mpr (sub_ne_zero.mpr he))
  rcases abs_eq_abs.mp (hv z) with h|h
  · exact hz ((hp z).symm.trans (sub_eq_zero.mpr h))
  · exact (abs_pos.mp hd) (by linarith only [h,hp z])

namespace DupEqual

def base : DupEqual.Slice := ![0,1,1]
def tall : DupEqual.Slice := ![1,0,0]
def step : DupEqual.Slice := ![0,1,0]

theorem along (v r : ℝ) :
    base + v • tall + r • step = ![v,1+r,1] := by
  funext i
  fin_cases i <;> simp [base,tall,step]

namespace Corner
variable (A : Corner)

theorem plus_nonneg {v : ℝ} (hv : -1 < v) : 0 ≤ A.K ![v,1,1] := by
  by_contra! hn
  let f : ℝ → Domain := fun r => ![r,v,1,1]
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f] <;> first | exact continuous_id | exact continuous_const
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : ∀ᶠ r : ℝ in 𝓝[>] 0, A.U (f r) < -r :=
    ((A.shU.cont.comp hc).continuousAt.continuousWithinAt (s := Set.Ioi 0)).eventually_lt
      ht.neg (by simpa [f,A.K_apply] using hn)
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,hr,he⟩ := (hr.and hz).exists
  have hb : rel (-v) < 1 := max_lt zero_lt_one (by linarith only [hv])
  have h₁ := rel_nonneg v
  have eq := A.odd r v 1 1
  rw [abs_one, max_eq_left (show -1 ≤ 1+2*r+2*rel v by linarith),
    max_eq_left (show 1 ≤ 1+2*r+2*rel v by linarith),
    max_eq_right (show -1-2*r+2*rel (-v) ≤ 1 by linarith),max_self,
    psi_of_le hr.le (show A.U ![r,v,1,1] ≤ -r from he.le)] at eq
  linarith only [eq,hr,psi_le (A.V ![r,v,1,1]) v,rel_abs v]

theorem near_diagonal :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      A.K (base + c • tall + r • step) = r ∧ A.K (base + c • tall + (-r) • step) = -r ∧
      A.K (base + c • tall) = 0 ∧ A.K (base + (-c) • tall + r • step) = r ∧
      A.K (base + (-c) • tall + (-r) • step) = -r ∧ A.K (base + (-c) • tall) = 0 := by
  obtain ⟨D,hD,hsh⟩ := A.shK.jet base
  have hk : A.K base = 0 := by rw [base,A.K_apply,A.hz,sub_self]
  have hJ : Shallow (fun x => rel (D x)) := A.shPos.of_jet (hD.rel_of_zero hk)
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsm : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from eventually_mem_nhdsWithin).and
      (ht.eventually_lt_const zero_lt_one)
  have hv (r : ℝ) (hr : -1 < r) : A.K (base + r • step) = r := by
    have he := along 0 r
    rw [zero_smul,add_zero] at he
    rw [he,A.K_apply,A.hz,abs_of_pos (show 0 < 1+r by linarith only [hr]),abs_one]
    ring
  obtain ⟨r,⟨hr,hr'⟩,hp,hn⟩ := (hsm.and ((hD step).and (hD (-step)))).exists
  rw [hk,zero_add,hv r (by linarith only [hr])] at hp
  rw [hk,zero_add,smul_neg,← neg_smul,hv (-r) (by linarith only [hr'])] at hn
  obtain ⟨L,hL⟩ := hsh.hinge_linear hJ (y := step)
    (mul_left_cancel₀ hr.ne' (by simpa only [mul_one] using hp.symm))
    (mul_left_cancel₀ hr.ne' (by simpa only [mul_neg_one] using hn.symm))
  have hy : L step = 1 := by
    rw [← hL]
    exact mul_left_cancel₀ hr.ne' (by simpa only [mul_one] using hp.symm)
  have hw : L tall = 0 := by
    obtain ⟨c,⟨hc,hc'⟩,hp,hn⟩ := (hsm.and ((hD tall).and (hD (-tall)))).exists
    have nonneg (v : ℝ) (hv : -1 < v) : 0 ≤ A.K (base + v • tall) := by
      have he := along v 0
      rw [zero_smul,add_zero,add_zero] at he
      rw [he]
      exact A.plus_nonneg hv
    have h₁ := nonneg c (by linarith)
    have h₂ := nonneg (-c) (by linarith)
    rw [hk,zero_add,hL] at hp
    rw [hk,zero_add,hL,map_neg,smul_neg,← neg_smul] at hn
    apply mul_left_cancel₀ hc.ne'
    rw [mul_zero]
    linarith only [hp,hn,h₁,h₂]
  have he : ∀ᶠ z in 𝓝 base, A.K z = L (z - base) := by
    filter_upwards [A.shK.jet_local hD] with z hz
    rw [hz,hk,zero_add,hL]
  have hray (x y : DupEqual.Slice) : Tendsto (fun r : ℝ => x + r • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := y)))
  filter_upwards [(hray base tall).eventually he.eventually_nhds,
    (hray base (-tall)).eventually he.eventually_nhds] with c hc hc'
  rw [smul_neg,← neg_smul] at hc'
  filter_upwards [(hray _ step).eventually hc,(hray _ (-step)).eventually hc,
    (hray _ step).eventually hc',(hray _ (-step)).eventually hc'] with r h₁ h₂ h₃ h₄
  rw [smul_neg,← neg_smul] at h₂ h₄
  rw [h₁,h₂,h₃,h₄,hc.self_of_nhds,hc'.self_of_nhds]
  simp [hw,hy]

end Corner
end DupEqual
end MaxFive
end
end

/- DupEqualCross -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace DupEqual

def Opp (a b : ℝ) := (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)

theorem opposite {a b z : ℝ} (h : a+b-2*z=0) (hg : 0 < rel a + rel b - 2*rel z) :
    Opp a b := by
  have hn (ha : a ≤ 0) (hb : b ≤ 0) : False := by
    rw [rel_of_nonpos ha,rel_of_nonpos hb] at hg
    linarith only [hg,rel_nonneg z]
  have hp (ha : 0 ≤ a) (hb : 0 ≤ b) : False := by
    rw [rel_of_nonneg ha,rel_of_nonneg hb] at hg
    linarith only [h,hg,le_rel z]
  rcases lt_or_ge a 0 with ha|ha
  · exact Or.inr ⟨ha,lt_of_not_ge (hn ha.le)⟩
  · have hb : b < 0 := lt_of_not_ge (hp ha)
    exact Or.inl ⟨lt_of_not_ge (fun h' => hn h' hb.le),hb⟩

namespace Corner
variable (A : Corner)

private theorem transport (z : DupEqual.Slice) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      A.K (base + c • z + r • step) = r →
      A.K (base + c • z + (-r) • step) = -r → A.K (base + c • z) = 0 →
      Opp (A.K (z + c • base + r • step)) (A.K (z + c • base + (-r) • step)) := by
  have hsh : Shallow (fun x => rel (A.K x)) := A.shPos
  filter_upwards [Four.kink_exchange A.shK base z step,Four.kink_exchange hsh base z step]
    with c h₁ h₂
  filter_upwards [h₁,h₂,eventually_mem_nhdsWithin] with r h₃ h₄ hr
  have hp : 0 < r := hr
  intro h₅ h₆ h₇
  apply opposite (z := A.K (z+c • base))
  · rw [← show _ = A.K (z+c • base+r • step) + A.K (z+c • base+(-r) • step) -
        2*A.K (z+c • base) from h₃]
    unfold Four.kink
    rw [h₅,h₆,h₇]
    ring
  · simp only [Four.kink,h₅,h₆,h₇,rel_of_nonneg hp.le,rel_of_nonpos (neg_nonpos.mpr hp.le),
      rel_of_nonneg le_rfl] at h₄
    linarith only [hp,h₄]

theorem exchange_signs :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      Opp (A.K ![1,c+r,c]) (A.K ![1,c-r,c]) ∧
      Opp (A.K ![1,-(c+r),-c]) (A.K ![1,-(c-r),-c]) := by
  filter_upwards [A.near_diagonal,A.transport tall,A.transport (-tall)] with c h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with r h₄ h₅ h₆
  rw [smul_neg,← neg_smul] at h₆
  obtain ⟨h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := h₄
  have hp (t : ℝ) : tall+c • base+t • step = ![1,c+t,c] := by
    funext i
    fin_cases i <;> simp [base,tall,step]
  have hn (t : ℝ) : -tall+c • base+t • step = -(![1,-(c+t),-c] : DupEqual.Slice) := by
    funext i
    fin_cases i <;> simp [base,tall,step]
  simpa only [hp,hn,A.K_even,sub_eq_add_neg] using And.intro (h₅ h₇ h₈ h₉) (h₆ h₁₀ h₁₁ h₁₂)

end Corner
end DupEqual
end MaxFive
end
end

/- DupEqualSlope -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace DupEqual

private theorem affineRay (a b : ℝ) :
    Tendsto (fun t : ℝ => a + t*b) (𝓝[>] 0) (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := a)).add (ht.mul (tendsto_const_nhds (x := b)))

private theorem offAxis (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, a + c*b ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [eventually_mem_nhdsWithin] with c hc
    rw [ha,zero_add]
    exact mul_ne_zero (show 0 < c from hc).ne' (h.resolve_left (not_not.mpr ha))
  exact (affineRay a b).eventually (eventually_ne_nhds ha)

private theorem absMixed (a b k : ℝ) (h : a ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      |a+r*b+d*k| - |a+r*b| = |a+(-r)*b+d*k| - |a+(-r)*b| := by
  rcases lt_or_gt_of_ne h with hn|hp
  · filter_upwards [(affineRay a b).eventually_lt_const hn,
      (affineRay a (-b)).eventually_lt_const hn] with r h₁ h₂
    rw [mul_neg,← neg_mul] at h₂
    filter_upwards [(affineRay _ k).eventually_lt_const h₁,
      (affineRay _ k).eventually_lt_const h₂] with d h₃ h₄
    rw [abs_of_neg h₃,abs_of_neg h₁,abs_of_neg h₄,abs_of_neg h₂]
    ring
  · filter_upwards [(affineRay a b).eventually_const_lt hp,
      (affineRay a (-b)).eventually_const_lt hp] with r h₁ h₂
    rw [mul_neg,← neg_mul] at h₂
    filter_upwards [(affineRay _ k).eventually_const_lt h₁,
      (affineRay _ k).eventually_const_lt h₂] with d h₃ h₄
    rw [abs_of_pos h₃,abs_of_pos h₁,abs_of_pos h₄,abs_of_pos h₂]
    ring

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def delta (f : E → ℝ) (x e : E) (d : ℝ) := f (x + d • e) - f x

/-- Summing two increments at opposite offsets exchanges the two inner offsets.
    A ridge containing the first two directions cancels in the pair. -/
theorem slope_exchange {f : E → ℝ} (hf : Shallow f) (z p y e : E) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      delta f (z+c • p+r • y) e d + delta f (z+(-c) • p+(-r) • y) e d =
      delta f (z+c • p+(-r) • y) e d + delta f (z+(-c) • p+r • y) e d := by
  induction hf with
  | lin l =>
    exact Eventually.of_forall fun c => Eventually.of_forall fun r =>
      Eventually.of_forall fun d => by
        simp only [delta,map_add,map_smul,smul_eq_mul]
        ring
  | ridge l =>
    by_cases h : l z = 0 ∧ l p = 0
    · exact Eventually.of_forall fun c => Eventually.of_forall fun r =>
        Eventually.of_forall fun d => by
          simp only [delta,map_add,map_smul,smul_eq_mul,h.1,h.2,mul_zero]
          exact add_comm _ _
    have hn := not_and_or.mp h
    filter_upwards [offAxis _ _ hn,offAxis (l z) (-(l p)) (hn.imp_right neg_ne_zero.mpr)]
      with c h₁ h₂
    rw [mul_neg,← neg_mul] at h₂
    filter_upwards [absMixed _ (l y) (l e) h₁,absMixed _ (l y) (l e) h₂] with r h₃ h₄
    filter_upwards [h₃,h₄] with d h₅ h₆
    simp only [delta,map_add,map_smul,smul_eq_mul]
    rw [h₅,h₆]
  | add _ _ ih ig =>
    filter_upwards [ih,ig] with c h₁ h₂
    filter_upwards [h₁,h₂] with r h₃ h₄
    filter_upwards [h₃,h₄] with d h₅ h₆
    unfold delta at *
    linarith only [h₅,h₆]
  | mul a _ ih =>
    filter_upwards [ih] with c h₁
    filter_upwards [h₁] with r h₂
    filter_upwards [h₂] with d h₃
    unfold delta at *
    linear_combination a*h₃

end DupEqual
end MaxFive
end
end

/- DupEqualOffsets -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace DupEqual
namespace Corner

variable (A : Corner)

def inc (s t d : ℝ) := A.V ![d,1,s,t] - A.V ![0,1,s,t]

def update (s t d : ℝ) := psi (A.U ![d,1,s,t]) d

theorem inc_exchange (a : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      A.inc (c+r) c (d*a) + A.inc (-(c+r)) (-c) (d*a) =
      A.inc (c-r) c (d*a) + A.inc (-(c-r)) (-c) (d*a) := by
  let z : Domain := ![0,1,0,0]
  let p : Domain := ![0,0,1,1]
  let y : Domain := ![0,0,1,0]
  let e : Domain := ![a,0,0,0]
  have he (c r d : ℝ) : delta A.V (z+c • p+r • y) e d = A.inc (c+r) c (d*a) := by
    have h₁ : z+c • p+r • y = ![0,1,c+r,c] := by
      funext i
      fin_cases i <;> simp [z,p,y]
    have h₂ : (![0,1,c+r,c] : Domain) + d • e = ![d*a,1,c+r,c] := by
      funext i
      fin_cases i <;> simp [e]
    rw [delta,h₁,h₂,inc]
  filter_upwards [slope_exchange A.shV z p y e] with c h₁
  filter_upwards [h₁] with r h₂
  filter_upwards [h₂] with d h₃
  simpa only [he,neg_add,neg_sub,sub_eq_add_neg,neg_neg,add_comm (-c) r] using h₃

theorem update_pos {s t : ℝ} (h : 0 < A.K ![1,s,t]) :
    ∀ᶠ d : ℝ in 𝓝 0, A.update s t d = d := by
  have hc : Continuous (fun r : ℝ => (![r,1,s,t] : Domain)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> first | exact continuous_id | exact continuous_const
  have ht : Tendsto (fun d : ℝ => |d|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto
  filter_upwards [ht.eventually_lt (A.shU.cont.comp hc).continuousAt.tendsto h] with d hd
  rw [update,psi_comm]
  exact psi_of_abs_le hd.le

theorem update_neg {s t : ℝ} (h : A.K ![1,s,t] < 0) :
    ∀ᶠ d : ℝ in 𝓝 0, A.update s t d = -d := by
  have hc : Continuous (fun r : ℝ => (![r,1,s,t] : Domain)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> first | exact continuous_id | exact continuous_const
  have ht : Tendsto (fun d : ℝ => |d|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto
  filter_upwards [ht.eventually_lt (A.shU.cont.comp hc).continuousAt.tendsto.neg
    (neg_pos.mpr h)] with d hd
  have he := psi_of_abs_le hd.le
  rw [psi_neg_right,neg_eq_iff_eq_neg] at he
  rw [update,psi_comm]
  exact he

end Corner
end DupEqual
end MaxFive
end
end

/- DupEqualIncs -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace DupEqual
namespace Corner

variable (A : Corner)

private theorem base_value {s t D : ℝ} (hD : max |s| |t| = D) (h : D < s+2) :
    A.V ![0,1,s,t] = 1+s-D := by
  have he := A.vAxis s t 1
  rw [hD,mul_one,rel_of_nonneg (sub_nonneg.mpr h.le)] at he
  rcases le_total (A.V ![0,1,s,t] + 1) 0 with hn|hp
  · rw [rel_of_nonpos hn] at he
    linarith only [he,h]
  · rw [rel_of_nonneg hp] at he
    linarith only [he]

theorem gate_value {s t d D : ℝ} (hn : -s ≤ s+2*d+2) (hp : |t| ≤ s+2*d+2)
    (hD : max (max (-s-2*d) s) |t| = D) :
    psi (A.V ![d,1,s,t]) 1 = 1+s+d-D-A.update s t d := by
  have he := A.odd d 1 s t
  rw [rel_of_nonneg zero_le_one,rel_of_nonpos (neg_nonpos.mpr zero_le_one),
    mul_zero,add_zero,mul_one,max_eq_left hn,max_eq_left hp,hD] at he
  unfold update
  linarith only [he]

private theorem inner_inc {s t d D Z : ℝ} (hn : -s ≤ s+2*d+2) (hp : |t| ≤ s+2*d+2)
    (hD : max (max (-s-2*d) s) |t| = D) (hZ : max |s| |t| = Z) (hz : Z < s+2)
    (hl : D < 2+s+d-|d|) (hr : s+d+|d| < D) :
    A.inc s t d = d+Z-D-A.update s t d := by
  have he := A.gate_value hn hp hD
  have hb : |A.update s t d| ≤ |d| := psi_abs_le _ _
  have hi : |psi (A.V ![d,1,s,t]) 1| < 1 := abs_lt.mpr
    ⟨by linarith only [he,hl,(abs_le.mp hb).2],by linarith only [he,hr,(abs_le.mp hb).1]⟩
  rw [psi_inner hi] at he
  rw [inc,he,A.base_value hZ hz]
  ring

theorem inc_top {s t d : ℝ} (hs : |t| < s) (hd : |d| < s) (hd' : -1 ≤ d) (hu : A.update s t d = d) :
    0 ≤ A.inc s t d := by
  have hs' := (abs_nonneg _).trans hs.le
  have h₁ := (abs_lt.mp hd).1
  have he := A.gate_value (s := s) (t := t) (d := d) (D := s) (by linarith) (by linarith)
    (by rw [max_eq_right (show -s-2*d ≤ s by linarith),max_eq_left hs.le])
  have h₂ := (psi_eq_top_iff (E := A.V ![d,1,s,t]) zero_lt_one).mp (by linarith only [he,hu])
  rw [inc,A.base_value (D := s) (by rw [abs_of_nonneg hs',max_eq_left hs.le]) (by linarith)]
  linarith only [h₂]

theorem inc_bottom {c r d : ℝ} (hc : c < 1/8) (hr : r < c/2) (hd : |d| < r/4) :
    A.inc (-(c+r)) (-c) d = 3*d - A.update (-(c+r)) (-c) d := by
  have h₀ := abs_nonneg d
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  have hc₀ : 0 ≤ c := by linarith
  rw [A.inner_inc (D := c+r-2*d) (Z := c+r) (by linarith)
    (by rw [abs_neg,abs_of_nonneg hc₀]; linarith)
    (by rw [neg_neg,abs_neg,abs_of_nonneg hc₀,max_eq_left (show -(c+r) ≤ c+r-2*d by linarith),max_eq_left (by linarith)])
    (by rw [abs_neg,abs_neg,abs_of_nonneg hc₀,abs_of_nonneg (show 0 ≤ c+r by linarith),
      max_eq_left (by linarith)]) (by linarith) (by linarith) (by linarith)]
  ring

theorem inc_middle {s t d c r : ℝ} (hc : c < 1/8) (hr : r < c/2) (hd : |d| < r/4)
    (hs : |s| = c-r) (ht : |t| = c) :
    A.inc s t d = d - A.update s t d := by
  have h₀ := abs_nonneg d
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs.le
  rw [A.inner_inc (D := c) (Z := c) (by linarith)
    (by rw [ht]; linarith) (by rw [ht,max_eq_right (max_le (by linarith) (by linarith))])
    (by rw [hs,ht,max_eq_right (by linarith)]) (by linarith) (by linarith) (by linarith)]
  ring

end Corner
end DupEqual
end MaxFive
end
end

/- DupEqual -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace DupEqual
namespace Corner

variable (A : Corner)

private theorem outside_pos {s t : ℝ} (hs : |t| < s) : 0 ≤ A.K ![1,s,t] := by
  by_contra! hn
  have hu : ∀ᶠ d : ℝ in 𝓝[>] 0, A.update s t d = -d :=
    (A.update_neg hn).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,he,h₀⟩ := (hu.and (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from
    eventually_mem_nhdsWithin)).exists
  have hs₀ := lt_of_le_of_lt (abs_nonneg _) hs
  have hv := A.gate_value (s := s) (t := t) (d := d) (D := s) (by linarith) (by linarith)
    (by rw [max_eq_right (show -s-2*d ≤ s by linarith),max_eq_left hs.le])
  have hb := psi_le (A.V ![d,1,s,t]) 1
  rw [abs_one] at hb
  linarith only [he,h₀,hv,hb]

def balance (c r d : ℝ) : Prop :=
  A.inc (c+r) c d + A.inc (-(c+r)) (-c) d =
  A.inc (c-r) c d + A.inc (-(c-r)) (-c) d

private theorem forces_order {c r : ℝ} (hc : c < 1/8) (hr₀ : 0 < r) (hr : r < c/2)
    (hp : Opp (A.K ![1,c+r,c]) (A.K ![1,c-r,c])) :
    ∀ᶠ d : ℝ in 𝓝 0, A.balance c r d →
      A.update (-(c-r)) (-c) d ≤ A.update (-(c+r)) (-c) d := by
  have hc₀ : 0 ≤ c := by linarith
  have hs : |c| < c+r := by rw [abs_of_nonneg hc₀]; linarith
  obtain ⟨hp₁,hp₂⟩ := Or.resolve_right hp (fun h => h.1.not_ge (A.outside_pos hs))
  have ht : Tendsto (fun d : ℝ => |d|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto
  filter_upwards [A.update_pos hp₁,A.update_neg hp₂,
    ht.eventually_lt_const (show 0 < r/4 by linarith)] with d h₁ h₂ hd
  intro he
  have ha : |c-r| = c-r := abs_of_nonneg (by linarith)
  have h₃ := A.inc_top hs (show |d| < c+r by linarith) (by linarith [(abs_lt.mp hd).1]) h₁
  have h₄ := A.inc_bottom hc hr hd
  have h₅ := A.inc_middle hc hr hd ha (abs_of_nonneg hc₀)
  have h₆ := A.inc_middle hc hr hd ((abs_neg _).trans ha) ((abs_neg _).trans (abs_of_nonneg hc₀))
  unfold balance at he
  linarith only [h₂,h₃,h₄,h₅,h₆,he]

theorem impossible (A : Corner) : False := by
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨c,hc,hc',h₁,h₂,h₃⟩ := (hpos.and ((ht.eventually_lt_const
    (show (0:ℝ) < 1/8 by norm_num)).and (A.exchange_signs.and
      ((A.inc_exchange 1).and (A.inc_exchange (-1)))))).exists
  obtain ⟨r,hr,hr',⟨hp,hn⟩,he,he'⟩ := (hpos.and ((ht.eventually_lt_const
    (show (0:ℝ) < c/2 by linarith)).and (h₁.and (h₂.and h₃)))).exists
  have h := A.forces_order hc' hr hr' hp
  rcases hn with ⟨hu,hv⟩|⟨hu,hv⟩
  · have hm : Tendsto (fun d : ℝ => -d) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
    obtain ⟨d,hd,hd',h₄,h₅,h₆⟩ := (hpos.and
      (he'.and (hm.eventually (h.and ((A.update_pos hu).and (A.update_neg hv)))))).exists
    have h₇ := h₄ (by simpa only [balance,mul_neg_one] using hd')
    linarith only [hd,h₅,h₆,h₇]
  · obtain ⟨d,hd,hd',h₄,h₅,h₆⟩ := (hpos.and
      (he.and (ht.eventually (h.and ((A.update_neg hu).and (A.update_pos hv)))))).exists
    have h₇ := h₄ (by simpa only [balance,mul_one] using hd')
    linarith only [hd,h₅,h₆,h₇]

end Corner
end DupEqual

theorem DupAxis.Frame.equal_coord_impossible {m : Single} (f : DupAxis.Frame m)
    (hu : f.U.Equal) (hv : f.V.Coord) : False :=
  (f.cornerOf hu hv).impossible

end MaxFive
end
end

/- SingleFinish -/
section
theorem MaxFive.Single.impossible (m : MaxFive.Single) : False := by
  obtain ⟨C,c⟩ := m.collision
  obtain ⟨_,f,h⟩ := MaxFive.DupAxis.classify C c
  rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact f.strict_both u v
  · exact f.equal_strict u v
  · exact f.coord_strict u v
  · exact f.equal_coord_impossible u v
  · exact f.both_coord_impossible u v
end

/- Twin -/
section
noncomputable section
namespace MaxFive

namespace Gate
variable (u : Gate)

def flip : Gate where
  s := u.s
  sign := u.sign
  g x := -u.g x
  sh := u.sh.neg
  shift x t := congrArg Neg.neg (u.shift x t)

/-- Parts already absorbed into the shallow summand can be moved back. -/
def out (e : ℝ) (x : X) := u.val x - e * u.s * u.g x

lemma flip_out (e : ℝ) (x : X) : u.flip.out (1-e) x = u.out e x := by
  change u.s * rel (-u.g x) - (1-e) * u.s * -u.g x =
    u.s * rel (u.g x) - e * u.s * u.g x
  linear_combination -u.s * rel_sub_neg (u.g x)

end Gate

namespace PairGate
variable (u : PairGate)

def flip : PairGate := ⟨u.toGate.flip, -u.delta, by simp [u.kill]⟩

lemma flip_minus : u.flip.minus = u.minus.flip := by
  have e : (fun x => -u.g x - (-u.delta) x) = (fun x => -(u.g x - u.delta x)) := by
    funext x
    rw [LinearMap.neg_apply]
    ring
  simp only [flip, minus, Gate.flip, e]

def w : Form X := u.s • u.delta

lemma w_apply (x : X) : u.w x = u.s * u.delta x := rfl

lemma w_unit : u.w unit5 = 0 := by rw [u.w_apply, u.kill, mul_zero]

lemma flip_w : u.flip.w = -u.w := by
  apply LinearMap.ext
  intro x
  change u.s * (-u.delta) x = -(u.s * u.delta x)
  simp

lemma w_zero (x : X) (h : u.w x = 0) : u.delta x = 0 := by
  rw [u.w_apply] at h
  rcases u.sign with hh|hh <;> rw [hh] at h <;> simpa using h

lemma minus_eq (x : X) (h : u.w x = 0) : u.minus.g x = u.g x := by
  change u.g x - u.delta x = u.g x
  rw [u.w_zero x h, sub_zero]

def gap (x : X) := u.val x - u.minus.val x

lemma gap_upper (x : X) : u.gap x ≤ rel (u.w x) := by
  have e := signed_rel_bound u.sign (u.g x) (u.g x - u.delta x)
  rw [sub_sub_cancel] at e
  exact e

lemma gap_lower (x : X) : min 0 (u.w x) ≤ u.gap x := by
  have e := signed_rel_bound u.sign (u.g x - u.delta x) (u.g x)
  rw [sub_right_comm, sub_self, zero_sub, mul_neg] at e
  rw [min_zero_rel, u.w_apply]
  change -rel (-(u.s * u.delta x)) ≤ u.s * rel (u.g x) - u.s * rel (u.g x - u.delta x)
  linarith only [e]

lemma gap_zero (x : X) (h : u.w x = 0) : u.gap x = 0 := by
  rw [gap, Gate.val, Gate.val, u.minus_eq x h]
  exact sub_self _

lemma gap_on (x : X) (hp : 0 ≤ u.g x) (hm : 0 ≤ u.minus.g x) : u.gap x = u.w x := by
  rw [gap, Gate.val, Gate.val, rel_of_nonneg hp, rel_of_nonneg hm, u.w_apply]
  change u.s * u.g x - u.s * (u.g x - u.delta x) = _
  ring

lemma gap_off (x : X) (hp : u.g x ≤ 0) (hm : u.minus.g x ≤ 0) : u.gap x = 0 := by
  rw [gap, Gate.val, Gate.val, rel_of_nonpos hp, rel_of_nonpos hm, mul_zero, mul_zero,
    sub_zero]

lemma off_of_gap (x : X) (h : u.w x ≠ 0) (e : u.gap x = 0) :
    u.g x ≤ 0 ∧ u.minus.g x ≤ 0 := by
  change u.s * rel (u.g x) - u.s * rel (u.minus.g x) = 0 at e
  have hn : u.s ≠ 0 := by rcases u.sign with h|h <;> simp [h]
  have k := mul_left_cancel₀ hn (sub_eq_zero.mp e)
  have n : ¬ (0 ≤ u.g x ∧ 0 ≤ u.minus.g x) :=
    fun g => h ((u.gap_on x g.1 g.2).symm.trans e)
  by_cases hp : u.g x ≤ 0
  · rw [rel_of_nonpos hp] at k
    exact ⟨hp, (le_rel _).trans_eq k.symm⟩
  have i := lt_of_not_ge hp
  exact (n ⟨i.le, le_of_not_gt fun l => by
    rw [rel_of_nonneg i.le, rel_of_nonpos l.le] at k
    exact i.ne' k⟩).elim

end PairGate

/-- A pair of end equations, allowing either choice of orientation
    for either of the two common gates. -/
structure Twin where
  N : X → ℝ
  T : X → ℝ
  shN : Shallow N
  shT : Shallow T
  invN : Invariant N
  invT : Invariant T
  α : Form X
  β : Form X
  slopeN : α unit5 = 1
  slopeT : β unit5 = -1
  u : PairGate
  v : PairGate
  e : ℝ
  f : ℝ
  he : e = 0 ∨ e = 1
  hf : f = 0 ∨ f = 1
  posEq : ∀ x : X, peak5 x = N x - T x + α x + u.out e x + v.out f x - rel (-T x)
  negEq : ∀ x : X, peak5 x = N x - T x - β x + u.minus.out e x + v.minus.out f x + rel (-N x)

def Dual.twin (d : Dual) : Twin where
  N := d.N
  T := d.T
  shN := d.shN
  shT := d.shT
  invN := d.invN
  invT := d.invT
  α := d.α
  β := d.β
  slopeN := d.slopeN
  slopeT := d.slopeT
  u := d.u
  v := d.v
  e := 0
  f := 0
  he := .inl rfl
  hf := .inl rfl
  posEq x := by simpa only [Gate.out, zero_mul, sub_zero, Dual.p] using d.plus' x
  negEq x := by simpa only [Gate.out, zero_mul, sub_zero, Dual.q] using d.minus' x

namespace Twin
variable (m : Twin)

def swap : Twin := { m with
  u := m.v
  v := m.u
  e := m.f
  f := m.e
  he := m.hf
  hf := m.he
  posEq := fun x => by rw [m.posEq]; ring
  negEq := fun x => by rw [m.negEq]; ring }

def flip : Twin := { m with
  u := m.u.flip
  e := 1 - m.e
  he := by rcases m.he with h|h <;> simp [h]
  posEq := fun x => by
    change _ = _ + m.u.toGate.flip.out (1-m.e) x + _ - _
    rw [Gate.flip_out]
    exact m.posEq x
  negEq := fun x => by
    rw [PairGate.flip_minus, Gate.flip_out]
    exact m.negEq x }

def flipV : Twin := m.swap.flip.swap

def p (x : X) := rel (-m.T x)
def q (x : X) := rel (-m.N x)
def D : Form X := m.α + m.β - m.e • m.u.w - m.f • m.v.w
def Ap (x : X) := m.N x - m.T x + m.α x - m.e * m.u.s * m.u.g x - m.f * m.v.s * m.v.g x
def Am (x : X) := m.N x - m.T x - m.β x - m.e * m.u.s * m.u.minus.g x -
  m.f * m.v.s * m.v.minus.g x

lemma p_nonneg (x : X) : 0 ≤ m.p x := rel_nonneg _
lemma q_nonneg (x : X) : 0 ≤ m.q x := rel_nonneg _

theorem shAp : Shallow m.Ap :=
  ((((m.shN.sub m.shT).add (.lin m.α)).sub (m.u.sh.mul _)).sub (m.v.sh.mul _))

theorem shAm : Shallow m.Am :=
  ((((m.shN.sub m.shT).sub (.lin m.β)).sub (m.u.minus.sh.mul _)).sub (m.v.minus.sh.mul _))

lemma plus (x : X) : peak5 x = m.Ap x + m.u.val x + m.v.val x - m.p x := by
  rw [m.posEq, Ap, Gate.out, Gate.out, p]
  ring

lemma minus (x : X) : peak5 x = m.Am x + m.u.minus.val x + m.v.minus.val x + m.q x := by
  rw [m.negEq, Am, Gate.out, Gate.out, q]
  change _ - _ + (_ - _ * m.u.s * _) + (_ - _ * m.v.s * _) + _ = _
  ring

lemma sub_eq (x : X) : m.Ap x - m.Am x = m.D x := by
  simp only [Ap, Am, D, PairGate.minus, PairGate.w_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma balance (x : X) : m.p x + m.q x = m.D x + m.u.gap x + m.v.gap x := by
  rw [PairGate.gap, PairGate.gap]
  linarith only [m.plus x, m.minus x, m.sub_eq x]

lemma D_le (x : X) : -m.D x ≤ rel (m.u.w x) + rel (m.v.w x) := by
  linarith only [m.balance x, m.p_nonneg x, m.q_nonneg x,
    m.u.gap_upper x, m.v.gap_upper x]

lemma D_unit : m.D unit5 = 0 := by
  simp only [D, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, m.slopeN,
    m.slopeT, m.u.w_unit, m.v.w_unit, smul_zero]
  ring

lemma swap_D : m.swap.D = m.D := by
  change m.α + m.β - m.f • m.v.w - m.e • m.u.w = _
  rw [sub_right_comm]
  rfl

lemma flip_D : m.flip.D = m.D + m.u.w := by
  change m.α + m.β - (1-m.e) • m.u.flip.w - m.f • m.v.w = _
  rw [PairGate.flip_w, smul_neg, sub_smul, one_smul, D]
  abel

lemma flipV_D : m.flipV.D = m.D + m.v.w := by
  rw [flipV, swap_D, flip_D, swap_D]
  rfl

lemma both_zero {x : X} (h : m.p x + m.q x ≤ 0) : m.p x = 0 ∧ m.q x = 0 := by
  constructor <;> linarith only [m.p_nonneg x, m.q_nonneg x, h]

def singleP (h : Shallow m.p) : Single where
  R x := m.Ap x - m.p x
  sh := m.shAp.sub h
  u := m.u.toGate
  v := m.v.toGate
  eq x := by rw [m.plus]; ring

def singleQ (h : Shallow m.q) : Single where
  R x := m.Am x + m.q x
  sh := m.shAm.add h
  u := m.u.minus
  v := m.v.minus
  eq x := by rw [m.minus]; ring

def L : Form X := m.shAp.oddForm - m.D

lemma L_cross (x : X) : m.L x = m.Ap x - m.Am (-x) := by
  rw [L, LinearMap.sub_apply, Shallow.oddForm_apply]
  have h := m.sub_eq (-x)
  rw [map_neg] at h
  linarith only [h]

lemma L_unit : m.L unit5 = 2 := by
  have ha (x : X) (t : ℝ) : m.Ap (x + t • unit5) = m.Ap x + t := by
    rw [Ap, Ap, m.invN, m.invT, m.u.shift, m.v.shift, map_add, map_smul,
        m.slopeN, smul_eq_mul]
    ring
  have h₁ : m.Ap unit5 = m.Ap 0 + 1 := by simpa using ha 0 1
  have h₂ : m.Ap (-unit5) = m.Ap 0 + -1 := by simpa using ha 0 (-1)
  rw [L, LinearMap.sub_apply, Shallow.oddForm_apply, m.D_unit, h₁, h₂]
  ring

lemma cross (x : X) : peak5 x - peak5 (-x) - m.L x + m.p x + m.q (-x) =
    (m.u.val x - m.u.minus.val (-x)) + (m.v.val x - m.v.minus.val (-x)) := by
  rw [m.plus x, m.minus (-x), m.L_cross]
  ring

lemma cross_bound (x : X) : peak5 x - peak5 (-x) - m.L x + m.p x + m.q (-x) ≤
    rel (m.u.signedB x) + rel (m.v.signedB x) := by
  rw [m.cross]
  exact add_le_add (m.u.odd_bound x) (m.v.odd_bound x)

def oddData : OddData := OddData.ofUpper m.L m.u.signedB m.v.signedB m.L_unit
  m.u.signedB_unit m.v.signedB_unit fun x => by
    linarith only [m.cross_bound x, m.p_nonneg x, m.q_nonneg (-x)]

theorem kernel_zero (x : X) (hu : m.u.signedB x = 0) (hv : m.v.signedB x = 0) :
    m.p x = 0 ∧ m.q x = 0 := by
  have h := m.cross_bound x
  have k := m.cross_bound (-x)
  have e : peak5 x - peak5 (-x) = m.L x := m.oddData.kernel_eq x hu hv
  rw [map_neg, map_neg, map_neg, neg_neg, hu, hv, rel, neg_zero, max_self] at k
  rw [hu, hv, rel, max_self] at h
  exact m.both_zero (by linarith only [h,k,e,m.q_nonneg (-x),m.p_nonneg (-x)])

theorem kernel_nonneg (x : X) (hu : m.u.signedB x = 0) (hv : m.v.signedB x = 0) :
    0 ≤ m.T x ∧ 0 ≤ m.N x := by
  obtain ⟨hp,hq⟩ := m.kernel_zero x hu hv
  rw [p] at hp
  rw [q] at hq
  constructor <;> linarith only [hp,hq,le_rel (-m.T x),le_rel (-m.N x)]

end Twin
end MaxFive
end
end

/- TwinSplit -/
section
noncomputable section
namespace MaxFive

namespace Twin
variable (m : Twin)

/-- All values of the two signed displacements can be assigned independently. -/
def Free := ∀ a b : ℝ, ∃ x : X, m.u.w x = a ∧ m.v.w x = b

structure Rectangle (a b : ℝ) : Prop where
  free : m.Free
  d : m.D = -(a • m.u.w + b • m.v.w)
  lo : 0 ≤ a
  hi : a ≤ 1
  lo' : 0 ≤ b
  hi' : b ≤ 1

structure Parallel (a t : ℝ) : Prop where
  ne : m.v.w ≠ 0
  u : m.u.w = a • m.v.w
  d : m.D = -(t • m.v.w)
  lo : 0 ≤ a
  hi : a ≤ 1
  bot : 0 ≤ t
  top : 2*t ≤ a+1

theorem kill_D {x : X} (hu : m.u.w x = 0) (hv : m.v.w x = 0) : m.D x = 0 := by
  have a := m.D_le x
  have b := m.D_le (-x)
  rw [hu, hv, rel, max_self] at a
  rw [map_neg, map_neg, map_neg, hu, hv, neg_zero, rel, max_self] at b
  linarith only [a,b]

theorem kill_pq {x : X} (hu : m.u.w x = 0) (hv : m.v.w x = 0) :
    m.p x = 0 ∧ m.q x = 0 := by
  apply m.both_zero
  rw [m.balance, m.kill_D hu hv, m.u.gap_zero x hu, m.v.gap_zero x hv]
  simp

theorem collapse (hu : m.u.w = 0) (hv : m.v.w = 0) : Nonempty Single := by
  have h : m.p = fun _ => 0 := funext fun x =>
    (m.kill_pq (x := x) (by rw [hu]; rfl) (by rw [hv]; rfl)).1
  exact ⟨m.singleP (by rw [h]; exact Shallow.zero)⟩

lemma free_rectangle (h : m.Free) : ∃ a b, m.Rectangle a b := by
  obtain ⟨x,hx,kx⟩ := h 1 0
  obtain ⟨y,hy,ky⟩ := h 0 1
  have bounds (z : X) (hz : m.u.w z = 1 ∧ m.v.w z = 0 ∨ m.u.w z = 0 ∧ m.v.w z = 1) :
      0 ≤ -m.D z ∧ -m.D z ≤ 1 := by
    have a := m.D_le z
    have b := m.D_le (-z)
    rcases hz with ⟨e,f⟩|⟨e,f⟩ <;>
      norm_num [map_neg, e, f, rel] at a b <;>
      constructor <;> linarith only [a,b]
  obtain ⟨a,b⟩ := bounds x (.inl ⟨hx,kx⟩)
  obtain ⟨c,d⟩ := bounds y (.inr ⟨hy,ky⟩)
  refine ⟨-m.D x,-m.D y,h,?_,a,b,c,d⟩
  apply LinearMap.ext
  intro z
  let r := z - m.u.w z • x - m.v.w z • y
  have hu : m.u.w r = 0 := by simp [r, hx, hy]
  have hv : m.v.w r = 0 := by simp [r, kx, ky]
  have K := m.kill_D hu hv
  simp only [r, map_sub, map_smul, smul_eq_mul] at K
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination K

lemma free_swap (h : m.Free) : m.swap.Free := by
  intro a b
  obtain ⟨x,hx,kx⟩ := h b a
  exact ⟨x,kx,hx⟩

lemma free_flip (h : m.Free) : m.flip.Free := by
  intro a b
  obtain ⟨x,hx,kx⟩ := h (-a) b
  refine ⟨x,?_,kx⟩
  change m.u.flip.w x = a
  rw [PairGate.flip_w, LinearMap.neg_apply, hx, neg_neg]

namespace Rectangle
variable {m} {a b : ℝ}

lemma swap (h : m.Rectangle a b) : m.swap.Rectangle b a := by
  refine ⟨m.free_swap h.free,?_,h.lo',h.hi',h.lo,h.hi⟩
  rw [m.swap_D, h.d, add_comm]
  rfl

lemma flip (h : m.Rectangle a b) : m.flip.Rectangle (1-a) b := by
  refine ⟨m.free_flip h.free,?_,sub_nonneg.mpr h.hi,sub_le_self _ h.lo,h.lo',h.hi'⟩
  change m.flip.D = -((1 - a) • m.u.flip.w + b • m.v.w)
  rw [m.flip_D, h.d, PairGate.flip_w]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
  ring

lemma flipV (h : m.Rectangle a b) : m.flipV.Rectangle a (1-b) := h.swap.flip.swap

lemma orient (h : m.Rectangle a b) :
    ∃ (n : Twin) (c d : ℝ), n.Rectangle c d ∧ c < 1 ∧ d < 1 := by
  rcases lt_or_eq_of_le h.hi with p|p
  · rcases lt_or_eq_of_le h.hi' with q|q
    · exact ⟨m,a,b,h,p,q⟩
    · exact ⟨m.flipV,a,1-b,h.flipV,p,by rw [q]; norm_num⟩
  · rcases lt_or_eq_of_le h.hi' with q|q
    · exact ⟨m.flip,1-a,b,h.flip,by rw [p]; norm_num,q⟩
    · exact ⟨m.flip.flipV,1-a,1-b,h.flip.flipV,by rw [p]; norm_num,by rw [q]; norm_num⟩
end Rectangle

theorem exists_one {l : Form X} (h : l ≠ 0) : ∃ x : X, l x = 1 := by
  obtain ⟨y,e⟩ : ∃ y, l y ≠ 0 := by
    by_contra! bad
    exact h (LinearMap.ext bad)
  exact ⟨(l y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e]⟩

lemma dependent (hv : m.v.w ≠ 0) (h : ¬ m.Free) : ∃ a : ℝ, m.u.w = a • m.v.w := by
  obtain ⟨y,hy⟩ := exists_one hv
  have z : ∀ x : X, m.v.w x = 0 → m.u.w x = 0 := by
    intro x hx
    by_contra he
    apply h
    intro a b
    refine ⟨((a - b * m.u.w y) / m.u.w x) • x + b • y, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        div_mul_cancel₀ _ he, sub_add_cancel]
    simp [hx,hy]
  refine ⟨m.u.w y, LinearMap.ext fun x => ?_⟩
  have s := z (x - m.v.w x • y) (by simp [hy])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at s
  rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
  exact s

lemma dep_ratio (hv : m.v.w ≠ 0) (h : ¬ m.Free) :
    ∃ (n : Twin) (a : ℝ), n.v.w ≠ 0 ∧ n.u.w = a • n.v.w ∧ 0 ≤ a ∧ a ≤ 1 := by
  obtain ⟨b,hb⟩ := m.dependent hv h
  have H : ∃ n : Twin, n.v.w ≠ 0 ∧ n.u.w = |b| • n.v.w := by
    rcases le_total 0 b with e|e
    · exact ⟨m,hv,by rw [abs_of_nonneg e,hb]⟩
    · refine ⟨m.flip,hv,?_⟩
      change m.u.flip.w = |b| • m.v.w
      rw [PairGate.flip_w, hb, abs_of_nonpos e]
      exact (neg_smul b m.v.w).symm
  obtain ⟨n,hn,hb'⟩ := H
  rcases le_or_gt |b| 1 with e|e
  · exact ⟨n,|b|,hn,hb',abs_nonneg _,e⟩
  have pos : 0 < |b| := zero_lt_one.trans e
  refine ⟨n.swap, |b|⁻¹, ?_, ?_, (inv_pos.mpr pos).le, (inv_le_one₀ pos).mpr e.le⟩
  · change n.u.w ≠ 0
    rw [hb']
    exact smul_ne_zero pos.ne' hn
  · change n.v.w = |b|⁻¹ • n.u.w
    rw [hb', inv_smul_smul₀ pos.ne']

lemma parallel_of_ratio {a : ℝ} (hv : m.v.w ≠ 0) (h : m.u.w = a • m.v.w)
    (ha : 0 ≤ a) (ka : a ≤ 1) : ∃ (n : Twin) (t : ℝ), n.Parallel a t := by
  obtain ⟨x,hx⟩ := exists_one hv
  let t := -m.D x
  have e : m.D = -(t • m.v.w) := by
    apply LinearMap.ext
    intro y
    have z : m.v.w (y - m.v.w y • x) = 0 := by simp [hx]
    have r := m.kill_D (by rw [h, LinearMap.smul_apply, z, smul_zero]) z
    rw [map_sub, map_smul, smul_eq_mul] at r
    simp only [t, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination r
  have l := m.D_le x
  have r := m.D_le (-x)
  rw [h, LinearMap.smul_apply, hx, smul_eq_mul, mul_one, rel_of_nonneg ha,
    rel_of_nonneg zero_le_one] at l
  rw [map_neg, map_neg, map_neg, h, LinearMap.smul_apply, hx, smul_eq_mul, mul_one,
    rel_of_nonpos (neg_nonpos.mpr ha), rel_of_nonpos (neg_nonpos.mpr zero_le_one)] at r
  have ht : 0 ≤ t := by unfold t; linarith only [r]
  rcases le_or_gt (2*t) (a+1) with k|k
  · exact ⟨m,t,hv,h,e,ha,ka,ht,k⟩
  refine ⟨m.flip.flipV, a+1-t, ?_, ?_, ?_, ha, ka, sub_nonneg.mpr l, by linarith only [k]⟩
  · change m.v.flip.w ≠ 0
    rw [PairGate.flip_w]
    exact neg_ne_zero.mpr hv
  · change m.u.flip.w = a • m.v.flip.w
    rw [PairGate.flip_w, PairGate.flip_w, h, smul_neg]
  · rw [flipV_D, flip_D, e, h]
    change -(t • m.v.w) + a • m.v.w + m.v.w = -((a+1-t) • m.v.flip.w)
    rw [PairGate.flip_w, smul_neg, neg_neg, sub_smul, add_smul, one_smul]
    abel

theorem split_cases (m : Twin) :
    Nonempty Single ∨ (∃ (n : Twin) (a t : ℝ), n.Parallel a t) ∨
      (∃ (n : Twin) (a b : ℝ), n.Rectangle a b ∧ a < 1 ∧ b < 1) := by
  by_cases f : m.Free
  · obtain ⟨a,b,h⟩ := m.free_rectangle f
    exact .inr (.inr h.orient)
  have dep : ∀ n : Twin, n.v.w ≠ 0 → ¬ n.Free → ∃ (n : Twin) (a t : ℝ), n.Parallel a t := by
    intro n hn h
    obtain ⟨w,a,hw,e,ha,ka⟩ := n.dep_ratio hn h
    obtain ⟨v,t,k⟩ := w.parallel_of_ratio hw e ha ka
    exact ⟨v,a,t,k⟩
  by_cases v : m.v.w = 0
  · by_cases u : m.u.w = 0
    · exact .inl (m.collapse u v)
    · exact .inr (.inl (dep m.swap u (fun h => f (m.swap.free_swap h))))
  exact .inr (.inl (dep m v f))

end Twin
end MaxFive
end
end

/- TwinRect -/
section
noncomputable section
namespace MaxFive

open Filter
open scoped Topology

namespace PairGate
variable (u : PairGate)

/-- Consequences of the two strict activation states at a point
    where the displacement vanishes. -/
def Stable (x y : X) :=
  (0 < u.g x → u.gap y = u.w y) ∧ (u.g x < 0 → u.gap y = 0)

lemma stable_near (x : X) (e : u.w x = 0) : ∀ᶠ y in 𝓝 x, u.Stable x y := by
  have g : ContinuousAt u.g x := u.sh.cont.continuousAt
  have k : ContinuousAt u.minus.g x := u.minus.sh.cont.continuousAt
  rcases lt_trichotomy (u.g x) 0 with h|h|h
  · have c : u.minus.g x < 0 := by rw [u.minus_eq x e]; exact h
    filter_upwards [g.eventually (gt_mem_nhds h), k.eventually (gt_mem_nhds c)] with y p q
    exact ⟨fun a => (h.not_gt a).elim,fun _ => u.gap_off y (le_of_lt p) (le_of_lt q)⟩
  · exact Eventually.of_forall fun _ => ⟨fun a => (a.ne' h).elim,fun b => (b.ne h).elim⟩
  · have c : 0 < u.minus.g x := by rw [u.minus_eq x e]; exact h
    filter_upwards [g.eventually (lt_mem_nhds h), k.eventually (lt_mem_nhds c)] with y p q
    exact ⟨fun _ => u.gap_on y (le_of_lt p) (le_of_lt q), fun a => (h.not_gt a).elim⟩

lemma gap_le_zero {x : X} (h : u.w x ≤ 0) : u.gap x ≤ 0 :=
  (u.gap_upper x).trans_eq (rel_of_nonpos h)

lemma gap_nonneg {x : X} (h : 0 ≤ u.w x) : 0 ≤ u.gap x :=
  (min_eq_left h).symm.trans_le (u.gap_lower x)

end PairGate

lemma small_step {x : X} {P : X → Prop} (h : ∀ᶠ z in 𝓝 x, P z) (y : X) :
    ∃ t : ℝ, 0 < t ∧ P (x + t • y) := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (h0.smul_const y)
  exact (eventually_mem_nhdsWithin.and (ht.eventually h)).exists

namespace Twin
variable (m : Twin)

lemma stable_pair {x : X} (h : m.u.w x = 0) (k : m.v.w x = 0) (y : X) :
    ∃ t : ℝ, 0 < t ∧ m.u.Stable x (x + t • y) ∧ m.v.Stable x (x + t • y) :=
  small_step ((m.u.stable_near x h).and (m.v.stable_near x k)) y

lemma bound (x : X) : -m.D x ≤ m.u.gap x + m.v.gap x := by
  linarith only [m.balance x, m.p_nonneg x, m.q_nonneg x]

namespace Rectangle
variable {m} {a b : ℝ} (h : m.Rectangle a b)

include h

lemma balance (x : X) :
    m.p x + m.q x = m.u.gap x - a * m.u.w x + (m.v.gap x - b * m.v.w x) := by
  rw [m.balance, h.d, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma bound (x : X) : a*m.u.w x + b*m.v.w x ≤ m.u.gap x + m.v.gap x := by
  have l := m.bound x
  rwa [h.d, LinearMap.neg_apply, neg_neg, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at l

lemma u_zero_of_bound {x : X} (ha : 0 < a) (ka : a < 1) (hx : m.u.w x = 0)
    (e : b = 0 ∧ m.v.w x ≤ 0 ∨ m.v.w x = 0) : m.u.g x = 0 := by
  obtain ⟨z,hz,kz⟩ := h.free 1 0
  have low (y : X) (ey : m.v.w y = 0) : ∃ t : ℝ, 0 < t ∧ m.u.Stable x (x+t • y) ∧
      a * m.u.w (x+t • y) ≤ m.u.gap (x+t • y) := by
    obtain ⟨t,ht,s⟩ := small_step (m.u.stable_near x hx) y
    refine ⟨t,ht,s,?_⟩
    have r : m.v.w (x+t • y) = m.v.w x := by simp [ey]
    have l := h.bound (x+t • y)
    rw [r] at l
    have w : m.v.w x ≤ 0 := e.elim (fun g => g.2) (fun g => g.le)
    have q := m.v.gap_le_zero (r.trans_le w)
    have j : b * m.v.w x = 0 := e.elim (fun g => by rw [g.1,zero_mul]) (fun g =>
      by rw [g,mul_zero])
    linarith only [l,q,j]
  rcases lt_trichotomy (m.u.g x) 0 with p|p|p
  · obtain ⟨t,ht,s,l⟩ := low z kz
    rw [s.2 p, map_add, hx, map_smul, smul_eq_mul, hz, mul_one, zero_add] at l
    exact ((mul_pos ha ht).not_ge l).elim
  · exact p
  · obtain ⟨t,ht,s,l⟩ := low (-z) (by simp [kz])
    rw [s.1 p, map_add, hx, map_smul, smul_eq_mul, map_neg, hz, mul_neg, mul_one,
      zero_add] at l
    exact ((mul_lt_mul_of_pos_right ka ht).not_ge (by linarith only [l])).elim

lemma both_interior (ha : 0 < a) (ka : a < 1) (hb : 0 < b) (kb : b < 1)
    {x : X} (hx : m.u.w x = 0) (kx : m.v.w x = 0) :
    m.u.g x = 0 ∧ m.v.g x = 0 :=
  ⟨h.u_zero_of_bound ha ka hx (.inr kx),
    h.swap.u_zero_of_bound hb kb kx (.inr hx)⟩

lemma peak_on_kernel (ha : 0 < a) (ka : a < 1) (hb : 0 < b) (kb : b < 1)
    {x : X} (hx : m.u.w x = 0) (kx : m.v.w x = 0) : peak5 x = m.Ap x := by
  obtain ⟨p,q⟩ := h.both_interior ha ka hb kb hx kx
  rw [m.plus, (m.kill_pq hx kx).1, Gate.val, Gate.val, p, q]
  simp [rel]

lemma end_zero (eb : b = 0) {x : X}
    (hx : m.u.w x = 0) (kx : m.v.w x < 0) :
    m.v.g x ≤ 0 ∧ m.v.minus.g x ≤ 0 ∧ m.p x = 0 ∧ m.q x = 0 := by
  have l := h.bound x
  rw [eb,hx,m.u.gap_zero x hx,mul_zero,zero_mul,zero_add,zero_add] at l
  have e := le_antisymm (m.v.gap_le_zero kx.le) l
  obtain ⟨p,q⟩ := m.v.off_of_gap x kx.ne e
  refine ⟨p,q,m.both_zero ?_⟩
  rw [h.balance,eb,e,hx,m.u.gap_zero x hx]
  simp

lemma half_peak (ha : 0 < a) (ka : a < 1) (eb : b = 0) (x : X)
    (hx : m.u.w x = 0) (kx : m.v.w x < 0) : peak5 x = m.Ap x := by
  obtain ⟨p,_,q,_⟩ := h.end_zero eb hx kx
  have g := h.u_zero_of_bound ha ka hx (.inl ⟨eb,kx.le⟩)
  rw [m.plus, Gate.val, Gate.val, g, rel_of_nonpos p, q]
  simp [rel]

lemma cone_peak (ea : a = 0) (eb : b = 0) (x : X)
    (hx : m.u.w x < 0) (kx : m.v.w x < 0) : peak5 x = m.Ap x := by
  have l := h.balance x
  rw [ea,eb,zero_mul,zero_mul,sub_zero,sub_zero] at l
  have f := m.u.gap_le_zero hx.le
  have g := m.v.gap_le_zero kx.le
  have e := m.p_nonneg x
  have r := m.q_nonneg x
  have h₁ : m.u.gap x = 0 := by linarith only [l,f,g,e,r]
  have h₂ : m.v.gap x = 0 := by linarith only [l,f,g,e,r]
  have h₃ : m.p x = 0 := by linarith only [l,f,g,e,r]
  rw [m.plus, Gate.val, Gate.val, rel_of_nonpos (m.u.off_of_gap x hx.ne h₁).1,
    rel_of_nonpos (m.v.off_of_gap x kx.ne h₂).1, h₃]
  ring

end Rectangle
end Twin
end MaxFive
end
end

/- TwinParallel -/
section
noncomputable section
namespace MaxFive
namespace Twin
variable {m : Twin} {a t : ℝ}

/-- Every codimension-one section has a nonlinear odd part. -/
theorem no_hyperplane {w : Form X} (_hw : w ≠ 0) {f : X → ℝ} (hf : Shallow f)
    (h : ∀ x, w x = 0 → peak5 x = f x) : False := by
  have low := w.finrank_range_add_finrank_ker
  have hi := (LinearMap.range w).finrank_le
  obtain ⟨l,hl⟩ := hf.odd
  have b := oddPeak5_finrank_le (LinearMap.ker w) l fun x hx => by
    have e := LinearMap.mem_ker.mp hx
    rw [h _ e, h (-x) (by rw [map_neg,e,neg_zero]), hl]
  simp only [Module.finrank_pi, Fintype.card_fin, Module.finrank_self] at low hi
  omega

private lemma le_of_mul_le_mul_right_of_neg {a b c : ℝ} (h : a * c ≤ b * c) (hc : c < 0) :
    b ≤ a := le_of_not_gt fun k => h.not_gt (mul_lt_mul_of_neg_right k hc)

namespace Parallel
variable (h : m.Parallel a t)
include h

lemma uw (x : X) : m.u.w x = a * m.v.w x := by
  rw [h.u, LinearMap.smul_apply, smul_eq_mul]

lemma balance (x : X) :
    m.p x + m.q x = m.u.gap x + m.v.gap x - t*m.v.w x := by
  rw [m.balance, h.d, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma bound (x : X) : t*m.v.w x ≤ m.u.gap x + m.v.gap x := by
  linarith only [h.balance x, m.p_nonneg x, m.q_nonneg x]

lemma kill {x : X} (e : m.v.w x = 0) : m.u.w x = 0 := by rw [h.uw,e,mul_zero]

lemma pq {x : X} (e : m.v.w x = 0) : m.p x = 0 ∧ m.q x = 0 := m.kill_pq (h.kill e) e

lemma stable {x : X} (e : m.v.w x = 0) (c : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ y : X, m.v.w y = r*c ∧ m.u.Stable x y ∧ m.v.Stable x y := by
  obtain ⟨z,hz⟩ := exists_one h.ne
  obtain ⟨r,hr,hu,hv⟩ := m.stable_pair (h.kill e) e (c • z)
  exact ⟨r,hr,_,by simp [map_add, map_smul, e, hz, smul_eq_mul],hu,hv⟩

lemma pos_side {x : X} (e : m.v.w x = 0) :
    ∃ y : X, 0 < m.v.w y ∧ m.u.Stable x y ∧ m.v.Stable x y := by
  obtain ⟨r,hr,y,k,p,q⟩ := h.stable e 1
  exact ⟨y, by rw [k,mul_one]; exact hr,p,q⟩

lemma neg_side {x : X} (e : m.v.w x = 0) :
    ∃ y : X, m.v.w y < 0 ∧ m.u.Stable x y ∧ m.v.Stable x y := by
  obtain ⟨r,hr,y,k,p,q⟩ := h.stable e (-1)
  exact ⟨y, by rw [k,mul_neg_one]; exact neg_lt_zero.mpr hr,p,q⟩

lemma u_on {x : X} (e : m.v.w x = 0) (p : 0 < m.u.g x) : a ≤ t := by
  obtain ⟨y,hy,s,_⟩ := h.neg_side e
  have b := h.bound y
  rw [s.1 p,h.uw] at b
  exact le_of_mul_le_mul_right_of_neg
    (b.trans (add_le_of_nonpos_right (m.v.gap_le_zero hy.le))) hy

lemma v_on {x : X} (e : m.v.w x = 0) (p : 0 < m.v.g x) : 1 ≤ t := by
  obtain ⟨y,hy,_,s⟩ := h.neg_side e
  have b := h.bound y
  have l := m.u.gap_le_zero ((h.uw y).trans_le (mul_nonpos_of_nonneg_of_nonpos h.lo hy.le))
  rw [s.1 p] at b
  exact le_of_mul_le_mul_right_of_neg (by rw [one_mul]; linarith only [b,l]) hy

lemma v_off {x : X} (e : m.v.w x = 0) (p : m.v.g x < 0) : t ≤ a := by
  obtain ⟨y,hy,_,s⟩ := h.pos_side e
  have b := h.bound y
  rw [s.2 p, add_zero] at b
  have l := m.u.gap_upper y
  rw [h.uw, rel_of_nonneg (mul_nonneg h.lo hy.le)] at l
  exact le_of_mul_le_mul_right (b.trans l) hy

lemma both_off {x : X} (e : m.v.w x = 0) (p : m.u.g x < 0) (q : m.v.g x < 0) :
    t = 0 := by
  obtain ⟨y,hy,s,r⟩ := h.pos_side e
  have b := h.bound y
  rw [s.2 p, r.2 q, add_zero] at b
  exact le_antisymm (le_of_mul_le_mul_right (by rw [zero_mul]; exact b) hy) h.bot

lemma both_on {x : X} (e : m.v.w x = 0) (p : 0 < m.u.g x) (q : 0 < m.v.g x) :
    False := by
  obtain ⟨y,hy,s,r⟩ := h.neg_side e
  have b := h.bound y
  rw [s.1 p, r.1 q, h.uw, ← add_one_mul] at b
  have k := le_of_mul_le_mul_right_of_neg b hy
  linarith only [k,h.top,h.lo]

lemma threshold : a ≤ t := by
  by_contra! p
  apply no_hyperplane h.ne m.shAp
  intro x e
  have r : m.u.g x ≤ 0 := le_of_not_gt fun l => p.not_ge (h.u_on e l)
  have s : m.v.g x ≤ 0 := le_of_not_gt fun l => (p.trans_le h.hi).not_ge (h.v_on e l)
  rw [m.plus, Gate.val, Gate.val, rel_of_nonpos r, rel_of_nonpos s, (h.pq e).1]
  ring

lemma strong_off (ha : a < 1) {x : X} (e : m.v.w x = 0) : m.v.g x ≤ 0 := by
  by_contra! p
  linarith only [h.v_on e p,h.top,ha]

lemma strong_zero (p : a < t) {x : X} (e : m.v.w x = 0) : m.v.g x = 0 := by
  have ha : a < 1 := by linarith only [h.top,p]
  exact le_antisymm (h.strong_off ha e) (le_of_not_gt fun l => p.not_ge (h.v_off e l))

lemma strong_zero_of_weak_neg (ha : a < 1) (ht : 0 < t) {x : X}
    (e : m.v.w x = 0) (p : m.u.g x < 0) : m.v.g x = 0 :=
  le_antisymm (h.strong_off ha e) (le_of_not_gt fun q => ht.ne' (h.both_off e p q))

lemma peak_on (ha : a < 1) {x : X} (e : m.v.w x = 0) :
    peak5 x = m.Ap x + m.u.val x := by
  have k : m.v.val x = 0 := by rw [Gate.val, rel_of_nonpos (h.strong_off ha e), mul_zero]
  rw [m.plus,k, add_zero, (h.pq e).1, sub_zero]

lemma weak_changes (ha : a < 1) :
    (∃ x : X, m.v.w x = 0 ∧ m.u.g x < 0) ∧ (∃ x : X, m.v.w x = 0 ∧ 0 < m.u.g x) := by
  constructor
  · by_contra! bad
    apply no_hyperplane h.ne (m.shAp.add (m.u.sh.mul m.u.s))
    intro x e
    rw [h.peak_on ha e, Gate.val, rel_of_nonneg (bad x e)]
  · by_contra! bad
    apply no_hyperplane h.ne m.shAp
    intro x e
    rw [h.peak_on ha e, Gate.val, rel_of_nonpos (bad x e), mul_zero, add_zero]

lemma strong_b (p : a < t) {x : X} (e : m.v.w x = 0) : m.v.b x = 0 := by
  have k : m.v.w (-x) = 0 := by rw [map_neg,e,neg_zero]
  rw [m.v.b_apply,m.v.minus_eq (-x) k,h.strong_zero p e,h.strong_zero p k,sub_zero]

end Parallel
end Twin
end MaxFive
end
end

/- Flat -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Shallow

variable {V : Type} [AddCommGroup V] [Module ℝ V] {f : V → ℝ}

private theorem flat_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

private theorem small_lt {a b : ℝ} (h : a < b) (m n : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r * m + a < r * n + b := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have tend (x y : ℝ) : Tendsto (fun r : ℝ => r * y + x) (𝓝[>] 0) (𝓝 x) := by
    simpa using (ht.mul (tendsto_const_nhds (x := y))).add (tendsto_const_nhds (x := x))
  exact (tend a m).eventually_lt (tend b n) h

/-- The difference between the two opposite-ray sums is constant in the
transverse scale when the ray directions are perturbed towards one another. -/
theorem opposite_sum_exchange (hf : Shallow f) (x y z : V) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ k : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (f (x + c • y + r • z) + f (-(x + c • y) + r • z)) -
      (f (y + c • x + r • z) + f (-(y + c • x) + r • z)) = k := by
  obtain ⟨p, hp⟩ := hf.odd
  have hn (u : V) (r : ℝ) : f (u + (-r) • z) = f (-u + r • z) + p u - r * p z := by
    have h := hp (u + (-r) • z)
    simp only [neg_add, neg_smul, neg_neg, map_add, map_neg, map_smul, smul_eq_mul] at h
    rw [neg_smul]
    linarith
  filter_upwards [Four.kink_exchange hf x y z] with c hc
  refine ⟨2 * (f (x + c • y) - f (y + c • x)) - p (x + c • y) + p (y + c • x), ?_⟩
  filter_upwards [hc] with r hr
  unfold Four.kink at hr
  rw [hn, hn] at hr
  linarith

private def flatVal (A B C D E α β s t : ℝ) : ℝ :=
  max (max (max (A + s) (B - s)) (max (C + t) (D - t))) (E + α * s + β * t)

variable {A B C D E α β : ℝ} {z u v : V}

private theorem flat_scaled (hf : Shallow f)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) = flatVal A B C D E α β s t)
    {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    f (r • z + s • u + t • v) = flatVal (r*A) (r*B) (r*C) (r*D) (r*E) α β s t := by
  have hs : r * (s / r) = s := by field_simp
  have ht : r * (t / r) = t := by field_simp
  rw [show r • z + s • u + t • v = r • (z + (s/r) • u + (t/r) • v) by
        rw [smul_add, smul_add, smul_smul, smul_smul, hs, ht],
      hf.hom hr.le, h]
  simp only [flatVal, mul_max_of_nonneg _ _ hr.le, mul_add, mul_sub, hs, ht]
  rw [mul_left_comm r α, mul_left_comm r β, hs, ht]

private theorem far_first (hf : Shallow f)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) = flatVal A B C D E α β s t)
    {c : ℝ} (hc : |c| < 1) (hd : |α + β*c| < 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, f (u + c • v + r • z) + f (-(u + c • v) + r • z)
      = r * (A + B) + 2 := by
  obtain ⟨hc₁, hc₂⟩ := abs_lt.mp hc
  obtain ⟨hd₁, hd₂⟩ := abs_lt.mp hd
  have h₁ : (-1 : ℝ) < 1 := by norm_num
  filter_upwards [flat_pos, small_lt h₁ B A, small_lt hc₂ C A,
    small_lt (neg_lt.mp hc₁) D A, small_lt hd₂ E A, small_lt h₁ A B,
    small_lt (neg_lt.mp hc₁) C B, small_lt hc₂ D B, small_lt (neg_lt.mp hd₁) E B]
    with r hr hBA hCA hDA hEA hAB hCB hDB hEB
  have hpos : f (u + c • v + r • z) = r * A + 1 := by
    rw [show u + c • v + r • z = r • z + (1:ℝ) • u + c • v by rw [one_smul]; abel,
      flat_scaled hf h hr, flatVal]
    rw [max_eq_left (show r*B - 1 ≤ r*A + 1 by linarith only [hBA]),
      max_eq_left (max_le hCA.le (show r*D - c ≤ r*A + 1 by linarith only [hDA])),
      max_eq_left (show r*E + α*1 + β*c ≤ r*A + 1 by linarith only [hEA])]
  have hneg : f (-(u + c • v) + r • z) = r * B + 1 := by
    rw [show -(u + c • v) + r • z = r • z + (-1:ℝ) • u + (-c) • v by
          rw [neg_smul, neg_smul, one_smul]; abel,
      flat_scaled hf h hr, flatVal, sub_neg_eq_add, sub_neg_eq_add]
    rw [max_eq_right hAB.le, max_eq_left (max_le hCB.le hDB.le),
      max_eq_left (show r*E + α*(-1) + β*(-c) ≤ r*B + 1 by linarith only [hEB])]
  rw [hpos, hneg]
  ring

private theorem flat_balance (hf : Shallow f) (ha : |α| < 1) (hb : |β| < 1)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) = flatVal A B C D E α β s t) :
    A + B = C + D := by
  have hswap : ∀ s t : ℝ, f (z + s • v + t • u) = flatVal C D A B E β α s t := by
    intro s t
    rw [add_right_comm, h, flatVal, flatVal,
      max_comm (max (A+t) (B-t)) (max (C+s) (D-s)), add_right_comm E]
  have close {a : ℝ} (ha : |a| < 1) (b : ℝ) :
      ∀ᶠ c : ℝ in 𝓝[>] 0, |a + b*c| < 1 := by
    have hc : Continuous (fun c : ℝ => |a + b*c|) :=
      (continuous_const.add (continuous_const.mul continuous_id)).abs
    exact ((hc.continuousAt (x := 0)).eventually (eventually_lt_nhds
      (show |a + b*0| < 1 by simpa using ha))).filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ c : ℝ in 𝓝[>] 0, |c| < 1 := by
    simpa using close (a := 0) (by norm_num) 1
  obtain ⟨c, ⟨k, hk⟩, hc, ha', hb'⟩ := ((hf.opposite_sum_exchange u v z).and
    (hsmall.and ((close ha β).and (close hb α)))).exists
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, r * (A+B) + 2 - (r * (C+D) + 2) = k := by
    filter_upwards [hk, far_first hf h hc ha', far_first hf hswap hc hb'] with r hr h₁ h₂
    rwa [h₁, h₂] at hr
  obtain ⟨r, hr, hrk⟩ := (flat_pos.and he).exists
  obtain ⟨s, hs, hsk⟩ := (((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds).and he).exists
  have hz : (r-s) * (A+B - (C+D)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs.ne'))

/-- At a point on the positive diagonal, taking one coordinate as the
transverse variable reduces the envelope to the maximum of a hinge and a line. -/
private theorem diag_line {K F x : ℝ} (hx : 0 < x)
    (h : ∀ r : ℝ, f (z + r • u) = flatVal K K K K F α β (x+r) x) :
    ∀ r : ℝ, 0 ≤ x + r →
      f (z + r • u) = max (K + x + max r 0) (r * α + (F + α*x + β*x)) := by
  intro r hr
  rw [h, flatVal, max_eq_left (show K-(x+r) ≤ K+(x+r) by linarith),
    max_eq_left (show K-x ≤ K+x by linarith)]
  congr 1
  · rw [← max_add_add_left, add_zero, add_assoc]
  · ring

private theorem kink_line {x P Q m : ℝ} (hx : 0 < x) (hp : P < Q)
    (h : ∀ r : ℝ, 0 ≤ x + r → f (z + r • u) = max (P + max r 0) (r * m + Q)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Four.kink f z u r = 0 := by
  have h₀ : f z = Q := by simpa [max_eq_right hp.le] using h 0 (by simpa using hx.le)
  filter_upwards [flat_pos, (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds,
    small_lt hp 1 m, small_lt hp 0 (-m)] with r hr hrx h₁ h₂
  rw [Four.kink, h₀, h r (by linarith), h (-r) (by linarith),
    max_eq_left hr.le, max_eq_right (neg_nonpos.mpr hr.le), add_zero,
    max_eq_right (show P+r ≤ r*m+Q by linarith only [h₁]),
    max_eq_right (show P ≤ -r*m+Q by linarith only [h₂])]
  ring

private theorem kink_corner {x P Q m : ℝ} (hx : 0 < x) (hp : Q < P)
    (h : ∀ r : ℝ, 0 ≤ x + r → f (z + r • u) = max (P + max r 0) (r * m + Q)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Four.kink f z u r = r := by
  have h₀ : f z = P := by simpa [max_eq_left hp.le] using h 0 (by simpa using hx.le)
  filter_upwards [flat_pos, (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds,
    small_lt hp m 1, small_lt hp (-m) 0] with r hr hrx h₁ h₂
  rw [Four.kink, h₀, h r (by linarith), h (-r) (by linarith),
    max_eq_left hr.le, max_eq_right (neg_nonpos.mpr hr.le), add_zero,
    max_eq_left (show r*m+Q ≤ P+r by linarith only [h₁]),
    max_eq_left (show -r*m+Q ≤ P by linarith only [h₂])]
  ring

private theorem center_oriented {K F : ℝ} (hf : Shallow f) (hs : α + β ≤ 0)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) = flatVal K K K K F α β s t) :
    F ≤ K := by
  by_contra! hF
  have h₁ := small_lt hF 1 (α+β)
  have h₂ := small_lt (show α+β < 1 by linarith) F K
  obtain ⟨c, hc, hc₁, hc₂, hk⟩ :=
    (flat_pos.and (h₁.and (h₂.and (Four.kink_exchange hf z (u+v) u)))).exists
  have hcenter : ∀ r : ℝ, f (z + c • (u+v) + r • u) = flatVal K K K K F α β (c+r) c := by
    intro r
    rw [show z + c • (u+v) + r • u = z + (c+r) • u + c • v by
          rw [smul_add, add_smul]; abel, h]
  have hfar : ∀ r : ℝ, f (u+v + c • z + r • u) =
      flatVal (c*K) (c*K) (c*K) (c*K) (c*F) α β (1+r) 1 := by
    intro r
    rw [show u+v + c • z + r • u = c • z + (1+r) • u + (1:ℝ) • v by
          rw [add_smul, one_smul, one_smul]; abel, flat_scaled hf h hc]
  have hsmall : K+c < F+α*c+β*c := by linarith only [hc₁]
  have hlarge : c*F+α*1+β*1 < c*K+1 := by linarith only [hc₂]
  have hi := kink_line hc hsmall (diag_line hc hcenter)
  have hj := kink_corner zero_lt_one hlarge (diag_line zero_lt_one hfar)
  obtain ⟨r, hr, he, hleft, hright⟩ := (flat_pos.and (hk.and (hi.and hj))).exists
  exact hr.ne (hleft.symm.trans (he.trans hright))

/-- Choose a diagonal ray where the fifth slope cannot obstruct the outer fold. -/
private theorem center_le {K F : ℝ} (hf : Shallow f)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) = flatVal K K K K F α β s t) :
    F ≤ K := by
  by_cases hs : α + β ≤ 0
  · exact center_oriented hf hs h
  apply center_oriented (z := z) (u := -u) (v := -v) hf
    (show -α + -β ≤ 0 by linarith)
  intro s t
  rw [smul_neg, smul_neg, ← neg_smul, ← neg_smul, h, flatVal, flatVal, sub_neg_eq_add,
    sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg, max_comm (K-s), max_comm (K-t)]
  congr 1
  ring

/-- At the four-way tie the fifth label cannot be strictly higher. -/
private theorem flat_center (hf : Shallow f) (hbal : A+B = C+D)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) = flatVal A B C D E α β s t) :
    E + α*((B-A)/2) + β*((D-C)/2) ≤ (A+B)/2 := by
  let a := (B-A)/2
  let b := (D-C)/2
  let K := (A+B)/2
  apply center_le (z := z + a • u + b • v) (u := u) (v := v) (α := α) (β := β) hf
  intro s t
  rw [show z + a • u + b • v + s • u + t • v = z + (a+s) • u + (b+t) • v by
      rw [add_smul, add_smul]; abel, h, flatVal, flatVal,
    show A + (a+s) = K+s by dsimp [a, K]; ring,
    show B - (a+s) = K-s by dsimp [a, K]; ring,
    show C + (b+t) = K+t by dsimp [b, K]; linarith,
    show D - (b+t) = K-t by dsimp [b, K]; linarith]
  congr 1
  dsimp [a, b]
  ring

private theorem fifth_le (hbound : |α| + |β| ≤ 1) (hbal : A+B = C+D)
    (hc : E + α*((B-A)/2) + β*((D-C)/2) ≤ (A+B)/2) (s t : ℝ) :
    E + α*s + β*t ≤ max (max (A+s) (B-s)) (max (C+t) (D-t)) := by
  let M := max (max (A+s) (B-s)) (max (C+t) (D-t))
  let r := M - (A+B)/2
  have h₁ : A+s ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : B-s ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : C+t ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : D-t ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hx : |s-(B-A)/2| ≤ r := by
    dsimp [r]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |t-(D-C)/2| ≤ r := by
    dsimp [r]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hxy : α*(s-(B-A)/2) + β*(t-(D-C)/2) ≤ r := calc
    _ ≤ |α| * |s-(B-A)/2| + |β| * |t-(D-C)/2| := by
      rw [← abs_mul, ← abs_mul]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ |α| * r + |β| * r := add_le_add
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = (|α|+|β|) * r := (add_mul _ _ _).symm
    _ ≤ r := mul_le_of_le_one_left ((abs_nonneg _).trans hx) hbound
  change E + α*s + β*t ≤ M
  dsimp [r] at hxy
  linarith only [hc, hxy]

/-- Four distinct vertex slopes on an affine shallow slice have balanced intercepts. -/
theorem flat_four (hf : Shallow f) (z u v : V)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) = max (max (A+s) (B-s)) (max (C+t) (D-t))) :
    A+B = C+D := by
  apply flat_balance (z := z) (u := u) (v := v) (E := (A+B)/2) (α := 0) (β := 0)
    hf (by norm_num) (by norm_num)
  intro s t
  rw [h, flatVal]
  simp only [zero_mul, add_zero]
  have h₁ := le_max_left (A+s) (B-s)
  have h₂ := le_max_right (A+s) (B-s)
  exact (max_eq_left ((show (A+B)/2 ≤ max (A+s) (B-s) by linarith).trans (le_max_left _ _))).symm

/-- The strict coordinate bounds exclude the four vertex slopes, but allow
the fifth slope to lie anywhere on an open edge of the diamond. -/
theorem flat_five_strict (hf : Shallow f) (z u v : V)
    (hbound : |α| + |β| ≤ 1) (ha : |α| < 1) (hb : |β| < 1)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) =
      max (max (max (A+s) (B-s)) (max (C+t) (D-t))) (E + α*s + β*t)) :
    A+B = C+D ∧ ∀ s t : ℝ, E + α*s + β*t ≤ max (max (A+s) (B-s)) (max (C+t) (D-t)) := by
  have h' : ∀ s t : ℝ, f (z + s • u + t • v) = flatVal A B C D E α β s t := h
  have hb' := flat_balance hf ha hb h'
  exact ⟨hb', fifth_le hbound hb' (flat_center hf hb' h')⟩

/-- Classification of the five affine slopes on a shallow slice. A repeated
slope is merged by retaining the larger of its two intercepts. -/
theorem flat_five (hf : Shallow f) (z u v : V)
    (hbound : |α| + |β| ≤ 1)
    (h : ∀ s t : ℝ, f (z + s • u + t • v) =
      max (max (max (A+s) (B-s)) (max (C+t) (D-t))) (E + α*s + β*t)) :
    (|α| < 1 → |β| < 1 → A+B = C+D ∧
      ∀ s t : ℝ, E + α*s + β*t ≤ max (max (A+s) (B-s)) (max (C+t) (D-t))) ∧
    (α = 1 → max A E + B = C+D) ∧
    (α = -1 → A + max B E = C+D) ∧
    (β = 1 → A+B = max C E + D) ∧
    (β = -1 → A+B = C + max D E) := by
  have hα : |α| = 1 → β = 0 := fun ha =>
    abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have hβ : |β| = 1 → α = 0 := fun hb =>
    abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  refine ⟨fun ha hb => hf.flat_five_strict z u v hbound ha hb h, ?_, ?_, ?_, ?_⟩
  · intro ha
    apply hf.flat_four z u v
    intro s t
    rw [h, ha, hα (by simp [ha]), one_mul, zero_mul, add_zero, ← max_add_add_right]
    ac_rfl
  · intro ha
    apply hf.flat_four z u v
    intro s t
    rw [h, ha, hα (by simp [ha]), neg_one_mul, zero_mul, add_zero]
    simp only [sub_eq_add_neg]
    rw [← max_add_add_right, max_assoc (max (A+s) (B + -s)) (max (C+t) (D + -t)) (E + -s),
      max_comm (max (C+t) (D + -t)) (E + -s)]
    simp only [max_assoc]
  · intro hb
    apply hf.flat_four z u v
    intro s t
    rw [h, hb, hβ (by simp [hb]), one_mul, zero_mul, add_zero, ← max_add_add_right]
    ac_rfl
  · intro hb
    apply hf.flat_four z u v
    intro s t
    rw [h, hb, hβ (by simp [hb]), neg_one_mul, zero_mul, add_zero]
    simp only [sub_eq_add_neg]
    rw [← max_add_add_right]
    simp only [max_assoc]

end MaxFive.Shallow
end
end

/- SliceCone -/
section
noncomputable section
open Finset Filter Module
open scoped Topology
namespace MaxFive

namespace SliceCore

abbrev Shape (u v : Form X) (π : Equiv.Perm (Fin 5)) (α β : ℝ) : Prop :=
  ∀ x : X, u x = 0 ∧ v x = 0 ↔ ∃ c s t : ℝ,
    x (π 0) = c + s ∧ x (π 1) = c - s ∧
    x (π 2) = c + t ∧ x (π 3) = c - t ∧ x (π 4) = c + α*s + β*t

variable {u v : Form X} {π : Equiv.Perm (Fin 5)} {α β : ℝ} {f : X → ℝ}

theorem Shape.flip (h : Shape u v π α β) : ∃ ρ, Shape u v ρ (-α) β := by
  refine ⟨(Equiv.swap (0 : Fin 5) 1).trans π,fun x => ?_⟩
  change u x = 0 ∧ v x = 0 ↔ ∃ c s t : ℝ, x (π 1) = c + s ∧ x (π 0) = c - s ∧
    x (π 2) = c + t ∧ x (π 3) = c - t ∧ x (π 4) = c + -α*s + β*t
  rw [h x]
  constructor <;> rintro ⟨c,s,t,a,b,d,e,f⟩ <;>
    exact ⟨c,-s,t,by rw [b]; ring,by rw [a]; ring,d,e,by rw [f]; ring⟩

theorem Shape.exchange (h : Shape u v π α β) :
    Shape u v (((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans π) β α := by
  intro x
  change u x = 0 ∧ v x = 0 ↔ ∃ c s t : ℝ, x (π 2) = c + s ∧ x (π 3) = c - s ∧
    x (π 0) = c + t ∧ x (π 1) = c - t ∧ x (π 4) = c + β*s + α*t
  rw [h x]
  constructor <;> rintro ⟨c,s,t,a,b,d,e,f⟩ <;>
    exact ⟨c,t,s,d,e,a,b,by rw [f]; ring⟩

theorem Shape.orient (h : Shape u v π α β) : ∃ ρ, Shape u v ρ |α| β := by
  rcases le_total 0 α with pos|neg
  · rw [abs_of_nonneg pos]
    exact ⟨π,h⟩
  rw [abs_of_nonpos neg]
  exact h.flip

theorem peak_perm (π : Equiv.Perm (Fin 5)) (x : X) :
    peak5 x = max (max (max (x (π 0)) (x (π 1))) (max (x (π 2)) (x (π 3)))) (x (π 4)) := by
  apply le_antisymm
  · apply sup'_le
    intro i _
    obtain ⟨k,rfl⟩ := π.surjective i
    fin_cases k <;> simp
  · exact max_le (max_le (max_le (peak5_ge _ _) (peak5_ge _ _))
      (max_le (peak5_ge _ _) (peak5_ge _ _))) (peak5_ge _ _)

theorem close_ray (hf : Shallow f) (x y : X)
    (h : ∀ t : ℝ, 0 < t → peak5 (x + t • y) = f (x + t • y)) : peak5 x = f x := by
  have hc : Continuous peak5 :=
    Continuous.finset_sup'_apply (f := fun i : Fin 5 => fun w : X => w i)
      univ_nonempty fun i _ => continuous_apply i
  have hcont : Continuous (fun t : ℝ => x + t • y) := by fun_prop
  have lim : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have eq : (peak5 ∘ (fun t : ℝ => x + t • y)) =ᶠ[𝓝[>] 0] f ∘ (fun t : ℝ => x + t • y) :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono h
  exact tendsto_nhds_unique ((hc.tendsto x).comp lim) (((hf.cont.tendsto x).comp lim).congr' eq.symm)

theorem shape (hf : Shallow f) (u v : Form X) (hu : u unit5 = 0) (hv : v unit5 = 0)
    (h : ∀ x, u x = 0 → v x = 0 → peak5 x = f x) :
    ∃ (π : Equiv.Perm (Fin 5)) (α β : ℝ), 0 ≤ β ∧ β ≤ α ∧ α + β ≤ 1 ∧ Shape u v π α β := by
  let W := LinearMap.ker (u.prod v)
  have mem (x : X) : x ∈ W ↔ u x = 0 ∧ v x = 0 := by
    rw [show W = LinearMap.ker (u.prod v) from rfl,LinearMap.mem_ker]
    exact ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,
      fun e => Prod.ext e.1 e.2⟩
  obtain ⟨L,hL⟩ := hf.odd
  have odd (x : X) (hx : x ∈ W) : peak5 x - peak5 (-x) = L x := by
    obtain ⟨a,b⟩ := (mem x).mp hx
    obtain ⟨c,d⟩ := (mem (-x)).mp (W.neg_mem hx)
    rw [h x a b,h (-x) c d,hL]
  have hd : finrank ℝ W = 3 := by
    have hi := oddPeak5_finrank_le W L odd
    have lo := (LinearMap.range (u.prod v)).finrank_le
    have eq := (u.prod v).finrank_range_add_finrank_ker
    change finrank ℝ (LinearMap.range (u.prod v)) + finrank ℝ W = finrank ℝ X at eq
    simp only [X,finrank_pi,Fintype.card_fin,finrank_prod,finrank_self] at eq lo hi ⊢
    omega
  obtain ⟨ρ,a,b,bound,coord⟩ :=
    oddPeak5_coordinates W L ((mem _).mpr ⟨hu,hv⟩) odd hd
  have sh : Shape u v ρ a b := fun x => (mem x).symm.trans (coord x)
  obtain ⟨τ,hτ⟩ := sh.orient
  obtain ⟨σ,hσ⟩ := hτ.exchange.orient
  rcases le_total |a| |b| with ab|ba
  · exact ⟨σ,|b|,|a|,abs_nonneg _,ab,by rw [add_comm]; exact bound,hσ⟩
  exact ⟨_,|a|,|b|,abs_nonneg _,ba,bound,hσ.exchange⟩

def tuple (π : Equiv.Perm (Fin 5)) (a b c d e : ℝ) : X :=
  fun i => ![a,b,c,d,e] (π.symm i)

theorem flat (hf : Shallow f) (sh : Shape u v π α β)
    (hb : 0 ≤ β) (hba : β ≤ α) (hs : α + β ≤ 1) (y : X)
    (h : ∀ w, u w = u y → v w = v y → peak5 w = f w) :
    (α < 1 → y (π 0) + y (π 1) = y (π 2) + y (π 3) ∧
      ∀ s t : ℝ, y (π 4) + α*s + β*t ≤
        max (max (y (π 0)+s) (y (π 1)-s)) (max (y (π 2)+t) (y (π 3)-t))) ∧
    (α = 1 → max (y (π 0)) (y (π 4)) + y (π 1) = y (π 2) + y (π 3)) := by
  let S := tuple π 1 (-1) 0 0 α
  let T := tuple π 0 0 1 (-1) β
  have eS := (sh S).mpr ⟨0,1,0,by simp [S,tuple]⟩
  have eT := (sh T).mpr ⟨0,0,1,by simp [T,tuple]⟩
  have hd : |α| + |β| ≤ 1 := by
    rw [abs_of_nonneg (hb.trans hba),abs_of_nonneg hb]
    exact hs
  have hit (s t : ℝ) : f (y + s • S + t • T) =
      max (max (max (y (π 0)+s) (y (π 1)-s)) (max (y (π 2)+t) (y (π 3)-t)))
        (y (π 4)+α*s+β*t) := by
    rw [← h _ (by simp [eS.1,eT.1]) (by simp [eS.2,eT.2]),peak_perm π]
    simp [S,T,tuple,sub_eq_add_neg,mul_comm]
  have res := hf.flat_five y S T hd hit
  exact ⟨fun ha => res.1 (by rw [abs_of_nonneg (hb.trans hba)]; exact ha)
    (by rw [abs_of_nonneg hb]; exact hba.trans_lt ha),res.2.1⟩

end SliceCore

open SliceCore in
theorem Shallow.no_cone_peak {f : X → ℝ} (hf : Shallow f) (u v : Form X)
    (hu : u unit5 = 0) (hv : v unit5 = 0)
    (free : ∀ a b : ℝ, ∃ x : X, u x = a ∧ v x = b)
    (h : ∀ x, u x < 0 → v x < 0 → peak5 x = f x) : False := by
  obtain ⟨y,uy,vy⟩ := free (-1) (-1)
  have kernel (x : X) (ux : u x = 0) (vx : v x = 0) : peak5 x = f x := by
    apply close_ray hf x y
    intro t ht
    apply h <;> simp [map_add,map_smul,ux,vx,uy,vy,ht]
  obtain ⟨π,α,β,hb,hba,hs,sh⟩ := shape hf u v hu hv kernel
  let w := tuple π 0 1 0 0 0
  have small (p : Form X) (hp : p y = -1) : ∀ᶠ t : ℝ in 𝓝[>] 0, p (y + t • w) < 0 := by
    have hc : Continuous (fun t : ℝ => p (y + t • w)) :=
      p.continuous_of_finiteDimensional.comp (by fun_prop)
    exact ((hc.continuousAt (x := 0)).eventually (eventually_lt_nhds
      (show p (y + (0:ℝ) • w) < 0 by simp [hp]))).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨r,hr,ur,vr⟩ := (pos.and ((small u uy).and (small v vy))).exists
  have left := flat hf sh hb hba hs y (fun z uz vz => h z (by rw [uz,uy]; norm_num)
    (by rw [vz,vy]; norm_num))
  have right := flat hf sh hb hba hs (y + r • w) (fun z uz vz =>
    h z (uz.trans_lt ur) (vz.trans_lt vr))
  rcases lt_or_eq_of_le (show α ≤ 1 by linarith only [hb,hs]) with ha|ha
  · have e := (right.1 ha).1
    simp [w,tuple] at e
    linarith only [e,(left.1 ha).1,hr]
  · have e := right.2 ha
    simp [w,tuple] at e
    linarith only [e,left.2 ha,hr]

end MaxFive
end
end

