import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis

/- DupMixGap -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupMix
open Four

theorem along (z d : X) :
    Tendsto (fun t : ℝ => z + t • d) (𝓝[>] 0) (𝓝 z) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := z)).add (ht.smul (tendsto_const_nhds (x := d)))

theorem back (z d : X) :
    Tendsto (fun t : ℝ => z + (-t) • d) (𝓝[>] 0) (𝓝 z) := by
  simpa only [smul_neg,neg_smul] using along z (-d)

theorem small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin

theorem small_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r :=
  (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually_lt_const hr

private lemma cap_lt {a b t : ℝ} (h : a ≤ b) (ht : 0 ≤ t) :
    psi a t ≤ psi b t ∧ psi b t - psi a t ≤ b - a := by
  rw [psi_pos_clip ht,psi_pos_clip ht]
  have hm : min a t ≤ min b t := min_le_min h le_rfl
  refine ⟨max_le_max le_rfl hm,?_⟩
  have hmin : min b t - min a t ≤ b - a := by
    rcases le_total a t with ha|ha
    · rw [min_eq_left ha]
      linarith only [min_le_left b t]
    · rw [min_eq_right ha]
      linarith only [min_le_right b t,h]
  rcases le_total (-t) (min b t) with hb|hb
  · rw [max_eq_right hb]
    linarith only [hmin,le_max_right (-t) (min a t)]
  · rw [max_eq_left hb]
    linarith only [h,le_max_left (-t) (min a t)]

private lemma pair_cap {a b t : ℝ} (ht : 0 ≤ t) :
    min 0 (a+b) ≤ psi a t + psi b t ∧ psi a t + psi b t ≤ max 0 (a+b) := by
  rcases le_total a (-b) with h|h
  · obtain ⟨h₁,h₂⟩ := cap_lt h ht
    rw [psi_neg_left] at h₁ h₂
    constructor
    · linarith only [h₂,min_le_right (0:ℝ) (a+b)]
    · linarith only [h₁,le_max_left (0:ℝ) (a+b)]
  · obtain ⟨h₁,h₂⟩ := cap_lt h ht
    rw [psi_neg_left] at h₁ h₂
    constructor
    · linarith only [h₁,min_le_left (0:ℝ) (a+b)]
    · linarith only [h₂,le_max_right (0:ℝ) (a+b)]

def pair (f : X → ℝ) (z d : X) (t : ℝ) :=
  psi (f (z + t • d)) t + psi (f (z + (-t) • d)) t

private lemma sat {f : X → ℝ} (hf : Continuous f) {z : X} (hz : f z ≠ 0) (d : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, pair f z d t = 2 * psi (f z) t := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := hf.continuousAt.tendsto.comp (along z d)
  have h₂ := hf.continuousAt.tendsto.comp (back z d)
  rcases lt_or_gt_of_ne hz with hn|hp
  · have h : f z < -(0:ℝ) := by simpa using hn
    filter_upwards [small,h₁.eventually_lt ht.neg h,h₂.eventually_lt ht.neg h,
      (tendsto_const_nhds (x := f z)).eventually_lt ht.neg h] with t h₀ ha hb hc
    simp only [Function.comp_apply] at ha hb
    rw [pair,psi_of_le h₀.le ha.le,psi_of_le h₀.le hb.le,psi_of_le h₀.le hc.le]
    ring
  · filter_upwards [small,ht.eventually_lt h₁ hp,ht.eventually_lt h₂ hp,
      ht.eventually_lt_const hp] with t h₀ ha hb hc
    simp only [Function.comp_apply] at ha hb
    rw [pair,psi_of_ge h₀.le ha.le,psi_of_ge h₀.le hb.le,psi_of_ge h₀.le hc.le]
    ring

/-- Two symmetric differences with the same shallow fold on the transverse
axis cannot create a full two-unit jump after clipping. -/
theorem pair_gap {f : X → ℝ} (hf : Continuous f) (z d e : X) {β : ℝ} (hb : |β| < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, kink f z d t = -2 * β * t → kink f z e t = -2 * β * t →
      pair f z d t - pair f z e t < 2*t := by
  by_cases hz : f z = 0
  · filter_upwards [small] with t ht
    intro hd he
    simp only [kink,hz,mul_zero,sub_zero] at hd he
    have l := (pair_cap (a := f (z+t•e)) (b := f (z+(-t)•e)) ht.le).1
    have r := (pair_cap (a := f (z+t•d)) (b := f (z+(-t)•d)) ht.le).2
    rw [he] at l
    rw [hd] at r
    have s : max 0 (-2 * β * t) - min 0 (-2 * β * t) < 2*t := by
      have a := mul_lt_mul_of_pos_right (abs_lt.mp hb).1 ht
      have b := mul_lt_mul_of_pos_right (abs_lt.mp hb).2 ht
      rcases le_total 0 (-2 * β * t) with h|h
      · rw [max_eq_right h,min_eq_left h]
        linarith only [a]
      · rw [max_eq_left h,min_eq_right h]
        linarith only [b]
    exact lt_of_le_of_lt (sub_le_sub r l) s
  · filter_upwards [small,sat hf hz d,sat hf hz e] with t ht ha hb
    intro _ _
    rw [ha,hb,sub_self]
    exact mul_pos (by norm_num) ht

/-- Evenness on one line fixes the odd first differences on two parallel
directions in the quotient by that line. -/
theorem odd_same {f : X → ℝ} (hf : Shallow f) (z d e : X)
    (h : ∀ t : ℝ, f (z + t • (d-e)) = f (z + (-t) • (d-e))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (z + t • d) - f (z + (-t) • d) = f (z + t • e) - f (z + (-t) • e) := by
  obtain ⟨D,hD,hS⟩ := hf.jet z
  obtain ⟨l,hl⟩ := hS.odd
  have dif (a : X) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (z + t • a) - f (z + (-t) • a) = t * l a := by
    filter_upwards [hD a,hD (-a)] with t ha hb
    rw [ha,neg_smul,← smul_neg,hb,← hl]
    ring
  obtain ⟨t,ht,h₁⟩ := (small.and (dif (d-e))).exists
  rw [h t,sub_self,map_sub] at h₁
  have he : l d = l e := sub_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left ht.ne')
  filter_upwards [dif d,dif e] with t hd he'
  rw [hd,he',he]

end MaxFive.DupMix
end
end

/- DupEqualSystem -/
section
noncomputable section
namespace MaxFive

/-- A repeated vertex in a chart where the two axes move its two copies separately. -/
structure DupGrid where
  U : (Fin 4 → ℝ) → ℝ
  V : (Fin 4 → ℝ) → ℝ
  H : (Fin 4 → ℝ) → ℝ
  shU : Shallow U
  shV : Shallow V
  shH : Shallow H
  evU : ∀ z, U (-z) = U z
  evV : ∀ z, V (-z) = V z
  eq : ∀ a b s t : ℝ, max (max (s + 2 * max a b) (-s)) |t| =
    H ![a,b,s,t] + rel (U ![a,b,s,t] + a) + rel (V ![a,b,s,t] + b)
  odd : ∀ a b s t : ℝ,
    max (max (s + 2 * max a b) (-s)) |t| - max (max (-s - 2 * min a b) s) |t| =
    a + b + psi (U ![a,b,s,t]) a + psi (V ![a,b,s,t]) b
  axisU : ∀ a s t : ℝ, rel (U ![a,0,s,t] + a) = rel (s + 2 * a - max |s| |t|)
  axisV : ∀ b s t : ℝ, rel (V ![0,b,s,t] + b) = rel (s + 2 * b - max |s| |t|)
  offU : ∀ a s t : ℝ, 2 * |a| < |s+t| → 2 * |a| < |s-t| → H ![a,0,s,t] = max |s| |t|
  offV : ∀ b s t : ℝ, 2 * |b| < |s+t| → 2 * |b| < |s-t| → H ![0,b,s,t] = max |s| |t|

end MaxFive
end
end

/- DupEqualBounds -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupEqual

abbrev Slice := Fin 3 → ℝ

/-- The two saturation constants are determined by exchanging the curvatures
    of the same fold at two separated points on the slice. -/
theorem lower_saturates {E : DupEqual.Slice → ℝ} (hE : Shallow E)
    (u p q : Form DupEqual.Slice) (x y z : DupEqual.Slice)
    (xu : u x = 1) (xp : p x = 0) (xq : q x = 0)
    (yu : u y = 0) (yp : p y = 1) (yq : q y = 0)
    (zu : u z = 0) (zp : p z = 0) (zq : q z = 1)
    {k γ : ℝ} (hk : 0 < k)
    (h : ∀ a, psi (E a) (u a) = γ * u a + psi (|p a| - |q a|) (k * u a)) :
    γ - k = -1 := by
  have hmin := neg_le_psi (E (x+k • z)) (u (x+k • z))
  rw [h] at hmin
  simp only [map_add,map_smul,smul_eq_mul,xu,xp,xq,zu,zp,zq,mul_zero,add_zero,
    zero_add,mul_one,abs_one,abs_zero,abs_of_pos hk,zero_sub,
    psi_of_le hk.le (le_refl (-k))] at hmin
  have hmax := psi_le (E (x+k • y)) (u (x+k • y))
  rw [h] at hmax
  simp only [map_add,map_smul,smul_eq_mul,xu,xp,xq,yu,yp,yq,mul_zero,add_zero,
    zero_add,mul_one,abs_one,abs_zero,abs_of_pos hk,sub_zero,
    psi_of_ge hk.le (le_refl k)] at hmax
  by_contra hn
  have hlow : -1 < γ - k := lt_of_le_of_ne (by linarith only [hmin]) (Ne.symm hn)
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : ∀ᶠ c : ℝ in 𝓝[>] 0, c < k ∧ k * c < 1/2 := by
    refine (ht.eventually_lt_const hk).and ?_
    exact ((tendsto_const_nhds (x := k)).mul ht).eventually_lt_const (by simp)
  obtain ⟨c,hc,⟨hc₁,hc₂⟩,he⟩ := (hs.and (hsmall.and (Four.kink_exchange hE x z y))).exists
  obtain ⟨t,ht₀,ht₁,ht₂,he⟩ := (hs.and ((ht.eventually_lt_const hc).and
    ((ht.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)).and he))).exists
  have at_x (r : ℝ) (hr : |r| < c) :
      E (x + c • z + r • y) = γ + (|r| - c) := by
    have ha := h (x + c • z + r • y)
    simp only [map_add,map_smul,smul_eq_mul,xu,xp,xq,yu,yp,yq,zu,zp,zq,
      mul_zero,add_zero,zero_add,mul_one,abs_of_pos hc] at ha
    have ham : |(|r| - c)| ≤ k := abs_le.mpr
      ⟨by linarith only [abs_nonneg r,hc₁],by linarith only [hr,hk]⟩
    rw [psi_of_abs_le ham] at ha
    have hi : |psi (E (x + c • z + r • y)) 1| < 1 := by
      rw [ha]
      exact abs_lt.mpr ⟨by linarith only [hlow,hc₁,abs_nonneg r],
        by linarith only [hmax,hk,hr]⟩
    exact (psi_inner hi).symm.trans ha
  have at_z (r : ℝ) (hr : |r| < 1/2) :
      E (z + c • x + r • y) = (γ - k) * c := by
    have ha := h (z + c • x + r • y)
    simp only [map_add,map_smul,smul_eq_mul,xu,xp,xq,yu,yp,yq,zu,zp,zq,
      mul_zero,add_zero,zero_add,mul_one,abs_one] at ha
    rw [psi_of_le (mul_pos hk hc).le (show |r| - 1 ≤ -(k*c) by linarith only [hr,hc₂]),
      ← sub_eq_add_neg, ← sub_mul] at ha
    have b : |γ - k| < 1 := abs_lt.mpr ⟨hlow, by linarith only [hmax,hk]⟩
    have hi : |psi (E (z + c • x + r • y)) c| < c := by
      rw [ha,abs_mul,abs_of_pos hc]
      simpa using mul_lt_mul_of_pos_right b hc
    exact (psi_inner hi).symm.trans ha
  have hx : E (x + c • z) = γ - c := by
    simpa [sub_eq_add_neg] using at_x 0 (by simpa using hc)
  have hz : E (z + c • x) = (γ-k) * c := by simpa using at_z 0 (by norm_num)
  unfold Four.kink at he
  rw [at_x t (by simpa [abs_of_pos ht₀] using ht₁),
      at_x (-t) (by simpa [abs_of_pos ht₀] using ht₁),
      at_z t (by simpa [abs_of_pos ht₀] using ht₂),
      at_z (-t) (by simpa [abs_of_pos ht₀] using ht₂),
      hx,hz,abs_neg,abs_of_pos ht₀] at he
  linarith only [he,ht₀]

end MaxFive.DupEqual
end
end

/- DupEqualAxis -/
section
noncomputable section
namespace MaxFive
namespace DupEqual

theorem band {E : DupEqual.Slice → ℝ} (hE : Shallow E) (ev : ∀ x, E (-x) = E x)
    (u p q : Form DupEqual.Slice) (x y z : DupEqual.Slice)
    (xu : u x = 1) (xp : p x = 0) (xq : q x = 0)
    (yu : u y = 0) (yp : p y = 1) (yq : q y = 0)
    (zu : u z = 0) (zp : p z = 0) (zq : q z = 1)
    (h : ∀ a, psi (E a) (u a) = psi (|p a| - |q a|) (u a)) :
    ∀ a, E a = |p a| - |q a| := by
  let D := fun a => E a - (|p a| - |q a|)
  let U := {a : DupEqual.Slice | |(|p a| - |q a|)| < |u a|}
  have hu : u ≠ 0 := by
    intro e
    rw [e,LinearMap.zero_apply] at xu
    exact zero_ne_one xu
  have hop : IsOpen U := isOpen_lt
    (p.continuous_of_finiteDimensional.abs.sub q.continuous_of_finiteDimensional.abs).abs
    u.continuous_of_finiteDimensional.abs
  have hzero : ∀ a ∈ U, D a = 0 := by
    intro a ha
    have ha' : |(|p a| - |q a|)| < |u a| := ha
    have he : |psi (E a) (u a)| < |u a| := by
      rw [h, psi_abs]
      exact (min_le_left _ _).trans_lt ha'
    have he' := he
    rw [h] at he'
    apply sub_eq_zero.mpr
    rcases le_total 0 (u a) with h₁|h₁
    · rw [abs_of_nonneg h₁] at he he'
      rw [← psi_inner he,← psi_inner he',h]
    · rw [abs_of_nonpos h₁] at he he'
      have e := psi_inner_neg he
      rw [h,psi_inner_neg he'] at e
      exact neg_injective e.symm
  have hmeet (l : Form DupEqual.Slice) (hl : l ≠ 0) (hne : LinearMap.ker l ≠ LinearMap.ker u) :
      ∃ a ∈ U, l a = 0 := by
    obtain ⟨v,hv,hlv⟩ := Shallow.exists_ker_witness hu hl (Ne.symm hne)
    have hv' : ∃ w, u w = 0 ∧ |p w| = |q w| ∧ l w ≠ 0 := by
      by_contra! hbad
      have h₁ := hbad (y + z) (by simp [yu,zu]) (by simp [yp,yq,zp,zq])
      have h₂ := hbad (y - z) (by simp [yu,zu]) (by simp [yp,yq,zp,zq])
      rw [map_add] at h₁
      rw [map_sub] at h₂
      have hly : l y = 0 := by linarith
      have h₃ := hbad (v + (q v - p v) • y) (by simp [hv,yu]) (by simp [yp,yq])
      exact hlv (by simpa [hly] using h₃)
    obtain ⟨w,hw,hp,hn⟩ := hv'
    refine ⟨x - (l x / l w) • w, ?_, by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]⟩
    simp [U,xp,xq,xu,hw,abs_mul,hp]
  have hsh : Shallow D := hE.sub ((Shallow.ridge p).sub (.ridge q))
  have hz := hsh.zero_of_open_even u (fun a => by simp [D,ev]) hop hzero hmeet
    ⟨x,by simp [U,xu,xp,xq],by rw [xu]; norm_num⟩
  exact fun a => sub_eq_zero.mp (hz a)

theorem raw_difference (s t d : ℝ) :
    max (max (s + 2*d) (-s)) |t| - max (max (-s - 2*d) s) |t| =
    d + psi (|s+d| - |t|) d := by
  have h₁ : max (s+2*d) (-s) = |s+d| + d := by
    rw [abs_eq_max_neg,← max_add_add_right]
    congr 1 <;> ring
  have h₂ : max (-s - 2*d) s = |s+d| - d := by
    rw [abs_eq_max_neg,sub_eq_add_neg _ d,← max_add_add_right,max_comm]
    congr 1 <;> ring
  have hm (x y : ℝ) : max x y = y + rel (x-y) := by
    rw [rel,← max_add_add_left, add_zero,show y + (x-y) = x by ring, max_comm]
  rw [h₁,h₂,hm,hm,
    show |s+d|+d-|t| = |s+d|-|t|+d by ring,
    show |s+d|-d-|t| = |s+d|-|t|-d by ring]
  linarith only [rel_odd (|s+d|-|t|) d]

end DupEqual

open DupEqual in
theorem dup_equal_axis {k α : ℝ} {E : (Fin 3 → ℝ) → ℝ}
    (hk : 0 < k) (hE : Shallow E) (ev : ∀ z, E (-z) = E z)
    (h : ∀ s t u : ℝ, max (max (s + 2 * (k*u)) (-s)) |t| -
      max (max (-s - 2 * (k*u)) s) |t| = α*u + psi (E ![u,s,t]) u) :
    k = 1 ∧ α = 1 ∧ ∀ s t u : ℝ, E ![u,s,t] = |s+u|-|t| := by
  let u : Form DupEqual.Slice := LinearMap.proj 0
  let p : Form DupEqual.Slice := LinearMap.proj 1 + k • u
  let q : Form DupEqual.Slice := LinearMap.proj 2
  let x : DupEqual.Slice := ![1,-k,0]
  let y : DupEqual.Slice := ![0,1,0]
  let z : DupEqual.Slice := ![0,0,1]
  have xu : u x = 1 := rfl
  have xp : p x = 0 := by simp [p,u,x]
  have xq : q x = 0 := rfl
  have yu : u y = 0 := rfl
  have yp : p y = 1 := by simp [p,u,y]
  have yq : q y = 0 := rfl
  have zu : u z = 0 := rfl
  have zp : p z = 0 := by simp [p,u,z]
  have zq : q z = 1 := rfl
  have hclip (a : DupEqual.Slice) :
      psi (E a) (u a) = (k-α)*u a + psi (|p a| - |q a|) (k*u a) := by
    have ha := h (a 1) (a 2) (a 0)
    rw [raw_difference, show ![a 0,a 1,a 2] = a by funext i; fin_cases i <;> rfl] at ha
    change psi (E a) (a 0) = (k-α)*a 0 + psi (|a 1 + k * a 0| - |a 2|) (k*a 0)
    linarith only [ha]
  have hclip' (a : DupEqual.Slice) :
      psi (-E a) (u a) = (α-k)*u a + psi (|q a| - |p a|) (k*u a) := by
    rw [psi_neg_left, hclip, show |q a| - |p a| = -(|p a| - |q a|) by ring,psi_neg_left]
    ring
  have h₁ := lower_saturates hE u p q x y z xu xp xq yu yp yq zu zp zq hk hclip
  have h₂ := lower_saturates hE.neg u q p x z y xu xq xp zu zq zp yu yq yp hk hclip'
  have hk' : k = 1 := by linarith only [h₁,h₂]
  have hα : α = 1 := by linarith only [h₁]
  have hclip₀ (a : DupEqual.Slice) : psi (E a) (u a) = psi (|p a| - |q a|) (u a) := by
    simpa only [hk',hα,sub_self,zero_mul,zero_add,one_mul] using hclip a
  have hf := band hE ev u p q x y z xu xp xq yu yp yq zu zp zq hclip₀
  refine ⟨hk',hα,fun s t r => ?_⟩
  simpa [p,q,u,hk'] using hf ![r,s,t]

end MaxFive
end
end

/- DupMixSlice -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame
open Four DupMix

variable {m : Single} (f : Frame m)

theorem eq_axis_mix (hu : f.U.Equal) :
    f.U.p = 1 ∧ f.U.q = 1 ∧ f.α = 1 ∧
      ∀ s y u : ℝ, m.u.E (f.x s y u 0) = |s+u| - |y| := by
  have h (s t u : ℝ) :
      max (max (s + 2 * (f.U.p*u)) (-s)) |t| -
      max (max (-s - 2 * (f.U.p*u)) s) |t| =
        f.α*u + psi (m.u.E (f.mapU ![u,s,t])) u := by
    simpa only [← hu.2,max_self,min_self,f.mapU_apply] using f.oddU s t u
  obtain ⟨hp,hα,he⟩ := dup_equal_axis hu.1 (m.u.E_shallow.comp f.mapU)
    (fun z => by rw [map_neg,m.u.E_even]) h
  exact ⟨hp,hu.2.symm.trans hp,hα,fun s y u => he s y u⟩

def mid (u y : ℝ) := f.x (-u) y u 0
def tilt (a : ℝ) := f.x a 0 0 1

theorem mid_add (u y a b c : ℝ) :
    f.mid u y + c • f.mid a b = f.mid (u+c*a) (y+c*b) := by
  rw [mid,mid,mid,← f.x_smul,← f.x_add,mul_zero,add_zero,neg_add,mul_neg]

theorem tilt_add (u y a t : ℝ) :
    f.mid u y + t • f.tilt a = f.x (-u + t*a) y u t := by
  rw [mid,tilt,← f.x_smul,← f.x_add,mul_zero,add_zero,add_zero,mul_one,zero_add]

private theorem tilt_same (hu : f.U.Equal) (u y : ℝ) :
    ∀ t : ℝ, m.u.E (f.mid u y + t • (f.tilt 2 - f.tilt (-2))) =
      m.u.E (f.mid u y + (-t) • (f.tilt 2 - f.tilt (-2))) := by
  obtain ⟨_,_,_,he⟩ := f.eq_axis_mix hu
  have h : f.tilt 2 - f.tilt (-2) = f.x 4 0 0 0 := by
    rw [tilt,tilt,sub_eq_add_neg,f.x_neg,← f.x_add]
    norm_num
  intro t
  rw [h,mid,← f.x_smul,← f.x_smul,← f.x_add,← f.x_add]
  simp only [mul_zero,add_zero,he,neg_mul]
  rw [show -u + t * 4 + u = t*4 by ring,show -u + -(t*4) + u = -(t*4) by ring,abs_neg]

theorem mid_diff (hu : f.U.Equal) (u y : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      m.u.E (f.mid u y + t • f.tilt 2) - m.u.E (f.mid u y + (-t) • f.tilt 2) =
      m.u.E (f.mid u y + t • f.tilt (-2)) - m.u.E (f.mid u y + (-t) • f.tilt (-2)) :=
  odd_same m.u.E_shallow _ _ _ (f.tilt_same hu u y)

theorem mid_top (hu : f.U.Equal) (hv : f.V.Strict) (u y a : ℝ)
    {t : ℝ} (ht : 0 < t) :
    peak5 (f.mid u y + t • f.tilt a) =
      max (max (-u+t*a+2*(u+f.V.q*t)) (u-t*a)) |y| ∧
    peak5 (-(f.mid u y + t • f.tilt a)) =
      max (max (u-t*a-2*(u+f.V.p*t)) (-u+t*a)) |y| ∧
    peak5 (f.mid u y + (-t) • f.tilt a) =
      max (max (-u-t*a+2*(u-f.V.p*t)) (u+t*a)) |y| ∧
    peak5 (-(f.mid u y + (-t) • f.tilt a)) =
      max (max (u+t*a-2*(u-f.V.q*t)) (-u-t*a)) |y| := by
  obtain ⟨hp,hq,_,_⟩ := f.eq_axis_mix hu
  have h₁ := mul_lt_mul_of_pos_right (hv.1.trans hv.2) ht
  have h₂ : u+f.V.p*t ≤ u+f.V.q*t := by linarith only [h₁]
  have h₃ : u+-(f.V.q*t) ≤ u+-(f.V.p*t) := by linarith only [h₁]
  simp only [f.tilt_add,f.peak,f.peak_neg,hp,hq,one_mul,mul_neg,neg_mul,
    max_eq_right h₂,min_eq_left h₂,max_eq_left h₃,min_eq_right h₃,
    neg_add,neg_neg,sub_eq_add_neg]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem mix_odd (u y a t : ℝ) :
    peak5 (f.mid u y + t • f.tilt a) - peak5 (-(f.mid u y + t • f.tilt a)) =
      f.α*u + f.β*t + psi (m.u.E (f.mid u y + t • f.tilt a)) u +
      psi (m.v.E (f.mid u y + t • f.tilt a)) t := by
  rw [m.odd_eq,f.tilt_add,f.hc,f.hu,f.hv]

theorem mix_slopes (hv : f.V.Strict) {t : ℝ} (ht : 0 < t) :
    -t < f.V.p*t ∧ f.V.p*t < 0 ∧ 0 < f.V.q*t ∧ f.V.q*t < t := by
  obtain ⟨_,hp,hq⟩ := f.strict_boundsV hv
  exact ⟨by simpa using mul_lt_mul_of_pos_right (abs_lt.mp hp).1 ht,
    mul_neg_of_neg_of_pos hv.1 ht,mul_pos hv.2 ht,by simpa using mul_lt_mul_of_pos_right hq ht⟩

end MaxFive.DupAxis.Frame
end
end

/- DupMixMid -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame
open Four DupMix

variable {m : Single} (f : Frame m)

private lemma mid_low (hu : f.U.Equal) (hv : f.V.Strict)
    {u y a t : ℝ} (ha : a = 2 ∨ a = -2) (ht : 0 < t)
    (hu₀ : 0 < u) (hy : 4*t < |y|-u) :
    peak5 (f.mid u y + t • f.tilt a) = |y| ∧
    peak5 (-(f.mid u y + t • f.tilt a)) = |y| ∧
    peak5 (f.mid u y + (-t) • f.tilt a) = |y| ∧
    peak5 (-(f.mid u y + (-t) • f.tilt a)) = |y| := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := f.mid_top hu hv u y a ht
  obtain ⟨hp,_,_,hq⟩ := f.mix_slopes hv ht
  have ap : -2*t ≤ t*a ∧ t*a ≤ 2*t := by
    rcases ha with h|h <;> rw [h] <;> constructor <;> linarith only [ht]
  rw [h₁,h₂,h₃,h₄]
  refine ⟨max_eq_right (max_le ?_ ?_),max_eq_right (max_le ?_ ?_),
    max_eq_right (max_le ?_ ?_),max_eq_right (max_le ?_ ?_)⟩ <;>
    linarith only [ap.1,ap.2,hp,hq,hy,ht,hu₀]

private lemma mid_high (hu : f.U.Equal) (hv : f.V.Strict)
    {u y a t : ℝ} (ha : a = 2 ∨ a = -2) (ht : 0 < t) (hy : 4*t < u-|y|) :
    (peak5 (f.mid u y + t • f.tilt a) - peak5 (-(f.mid u y + t • f.tilt a))) -
      (peak5 (f.mid u y + (-t) • f.tilt a) - peak5 (-(f.mid u y + (-t) • f.tilt a))) =
        if a = 2 then 2*f.V.q*t else 2*f.V.p*t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := f.mid_top hu hv u y a ht
  obtain ⟨hp,hp₀,hq₀,hq⟩ := f.mix_slopes hv ht
  have ap : -2*t ≤ t*a ∧ t*a ≤ 2*t := by
    rcases ha with h|h <;> rw [h] <;> constructor <;> linarith only [ht]
  have hn := abs_nonneg y
  have hneg : max (u-t*a-2*(u+f.V.p*t)) (-u+t*a) ≤ |y| :=
    max_le (by linarith only [ap.1,hp,hy,hn]) (by linarith only [ap.2,ht,hy,hn])
  have hneg' : max (u+t*a-2*(u-f.V.q*t)) (-u-t*a) ≤ |y| :=
    max_le (by linarith only [ap.2,hq,hy,hn]) (by linarith only [ap.1,ht,hy,hn])
  have hpos : |y| ≤ max (-u+t*a+2*(u+f.V.q*t)) (u-t*a) :=
    le_max_of_le_right (by linarith only [ap.2,ht,hy])
  have hpos' : |y| ≤ max (-u-t*a+2*(u-f.V.p*t)) (u+t*a) :=
    le_max_of_le_right (by linarith only [ap.1,ht,hy])
  rw [h₁,h₂,h₃,h₄,max_eq_right hneg,max_eq_right hneg',max_eq_left hpos,max_eq_left hpos']
  rcases ha with ha|ha
  · rw [ha,ite_eq_left rfl,max_eq_left (by linarith only [ht,hq₀] :
        u-t*2 ≤ -u+t*2+2*(u+f.V.q*t)),
        max_eq_right (by linarith only [ht,hp] : -u-t*2+2*(u-f.V.p*t) ≤ u+t*2)]
    ring
  · rw [ha,ite_eq_right (by norm_num : (-2:ℝ) ≠ 2),
        max_eq_right (by linarith only [ht,hq] :
          -u+t*(-2)+2*(u+f.V.q*t) ≤ u-t*(-2)),
        max_eq_left (by linarith only [ht,hp₀] :
          u+t*(-2) ≤ -u-t*(-2)+2*(u-f.V.p*t))]
    ring

theorem mid_flat (hu : f.U.Equal) (hv : f.V.Strict)
    {u y a : ℝ} (ha : a = 2 ∨ a = -2) (hu₀ : 0 < u) (hy : u < |y|) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, kink m.v.E (f.mid u y) (f.tilt a) t = -2 * f.β * t := by
  obtain ⟨_,_,hal,he⟩ := f.eq_axis_mix hu
  have hb := (f.strict_boundsV hv).1
  have hz : m.u.E (f.mid u y) < -u := by
    rw [mid,he,neg_add_cancel,abs_zero]
    linarith only [hy]
  have near := m.u.E_shallow.cont.continuousAt.eventually (eventually_lt_nhds hz)
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      m.v.E (f.mid u y + t • f.tilt a) = -f.β*t ∧
      m.v.E (f.mid u y + (-t) • f.tilt a) = -f.β*t := by
    filter_upwards [small,small_lt (show 0 < (|y|-u)/4 by linarith only [hy]),
      (along _ (f.tilt a)).eventually near,(back _ (f.tilt a)).eventually near] with t ht hs h₁ h₂
    obtain ⟨hp,hp',hn,hn'⟩ := f.mid_low hu hv ha ht hu₀
      (show 4*t < |y|-u by linarith only [hs])
    have pos := f.mix_odd u y a t
    have neg := f.mix_odd u y a (-t)
    rw [hp,hp',hal,psi_of_le hu₀.le h₁.le] at pos
    rw [hn,hn',hal,psi_of_le hu₀.le h₂.le,psi_neg_right] at neg
    have inner (r : ℝ) (hr : psi r t = -f.β*t) : r = -f.β*t := by
      have hi : |psi r t| < t := by
        rw [hr,abs_mul,abs_neg,abs_of_pos ht]
        simpa using mul_lt_mul_of_pos_right hb ht
      exact (psi_inner hi).symm.trans hr
    exact ⟨inner _ (by linarith only [pos]),inner _ (by linarith only [neg])⟩
  have he0 : m.v.E (f.mid u y) = 0 := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ => m.v.E (f.mid u y + t • f.tilt a)) (𝓝[>] 0)
        (𝓝 (m.v.E (f.mid u y))) :=
      m.v.E_shallow.cont.continuousAt.tendsto.comp (along _ _)
    have hr : Tendsto (fun t : ℝ => -f.β*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -f.β)).mul ht
    exact tendsto_nhds_unique hlim (hr.congr' (heq.mono fun _ h => h.1.symm))
  filter_upwards [heq] with t h
  rw [kink,h.1,h.2,he0]
  ring

theorem mid_active (hu : f.U.Equal) (hv : f.V.Strict)
    {u y a : ℝ} (ha : a = 2 ∨ a = -2) (hy : |y| < u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      m.u.E (f.mid u y + t • f.tilt a) - m.u.E (f.mid u y + (-t) • f.tilt a) +
      pair m.v.E (f.mid u y) (f.tilt a) t + 2*f.β*t =
        if a = 2 then 2*f.V.q*t else 2*f.V.p*t := by
  obtain ⟨_,_,_,he⟩ := f.eq_axis_mix hu
  have hz : |m.u.E (f.mid u y)| < u := by
    rw [mid,he,neg_add_cancel,abs_zero,zero_sub,abs_neg,abs_abs]
    exact hy
  have near := m.u.E_shallow.cont.abs.continuousAt.eventually (eventually_lt_nhds hz)
  filter_upwards [small,small_lt (show 0 < (u-|y|)/4 by linarith only [hy]),
    (along _ (f.tilt a)).eventually near,(back _ (f.tilt a)).eventually near] with t ht hs h₁ h₂
  have h := f.mid_high hu hv ha ht (show 4*t < u-|y| by linarith only [hs])
  rw [f.mix_odd,f.mix_odd,psi_of_abs_le h₁.le,psi_of_abs_le h₂.le,psi_neg_right] at h
  rw [pair]
  linarith only [h]

end MaxFive.DupAxis.Frame
end
end

/- DupMixEqual -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame
open Four DupMix

variable {m : Single} (f : Frame m)

/-- The two tilted rays have different odd target differences. Their first
gate differences agree. Transporting the second gate's kink from the outer
plateau makes the remaining gap strictly smaller than required. -/
theorem equal_strict (hu : f.U.Equal) (hv : f.V.Strict) : False := by
  let z := f.mid 1 0
  let w := f.mid 1 3
  have ex (a : ℝ) := kink_exchange m.v.E_shallow z w (f.tilt a)
  obtain ⟨c,hc,hc',hp,hn⟩ :=
    (small.and ((small_lt (show (0:ℝ) < 1/2 by norm_num)).and ((ex 2).and (ex (-2))))).exists
  have hz : z + c • w = f.mid (1+c) (3*c) := by
    simp only [z,w,f.mid_add,one_mul,zero_add,mul_comm c]
  have hw : w + c • z = f.mid (1+c) 3 := by
    simp only [z,w,f.mid_add,mul_one,mul_zero,add_zero]
  rw [hz,hw] at hp hn
  have hy : |3*c| < 1+c := by rw [abs_lt]; constructor <;> linarith only [hc,hc']
  have hu₀ : 0 < 1+c := by linarith only [hc]
  have hl : 1+c < |(3:ℝ)| := by norm_num; linarith only [hc']
  have hg := pair_gap m.v.E_shallow.cont (f.mid (1+c) (3*c)) (f.tilt 2) (f.tilt (-2))
    (f.strict_boundsV hv).1
  have hf₁ := f.mid_flat hu hv (a := 2) (Or.inl rfl) hu₀ hl
  have hf₂ := f.mid_flat hu hv (a := -2) (Or.inr rfl) hu₀ hl
  have he₁ := f.mid_active hu hv (a := 2) (Or.inl rfl) hy
  have he₂ := f.mid_active hu hv (a := -2) (Or.inr rfl) hy
  suffices he : ∀ᶠ _ : ℝ in 𝓝[>] 0, False from he.exists.choose_spec
  filter_upwards [hp,hn,hg,hf₁,hf₂,he₁,he₂,f.mid_diff hu (1+c) (3*c)] with t ap an g fp fn ep en hd
  have gap := g (ap.trans fp) (an.trans fn)
  rw [ite_eq_left rfl] at ep
  rw [ite_eq_right (by norm_num : (-2:ℝ) ≠ 2)] at en
  have hq := congrArg (fun r : ℝ => r*t) (f.strict_formulaV hv).1
  linarith only [gap,ep,en,hd,hq]

end MaxFive.DupAxis.Frame
end
end

/- DupMixTable -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupMix

open DupStrict

structure Table (α σ c d e p q r a b i j z : ℝ) (U V H : ℝ → ℝ → ℝ) : Prop where
  ab : |α| < 1
  sign : σ = 1 ∨ σ = -1
  coreU : Core U
  coreV : Core V
  coreH : Core H
  start : U 1 0 = -α
  base : z ≤ 0
  Sodd : ∀ x y : ℝ, psi (U x y + (2*x+c*y)) x + psi (V x y + (d*x+e*y)) y = |x+y|
  Sfull : ∀ x y : ℝ,
    H x y + (a*x+b*y) + σ*rel (U x y + (2*x+c*y+σ*x)) + rel (V x y + (d*x+e*y+y)) =
      α*x+y+|x+y|
  Splate : ∀ y : ℝ, rel (V 0 y + (e*y+y)) = rel (2*y)
  Todd : ∀ x y : ℝ, α*x + y + psi (U x y + p*y) x +
    (if z = 0 then psi (V x y + (q*x+r*y)) y else -y) = 0
  Tfull : ∀ x y : ℝ, H x y + (i*x+j*y) + σ*rel (U x y + (p*y+σ*x)) +
    (if z = 0 then rel (V x y + (q*x+r*y+y)) else 0) = 0

end MaxFive.DupMix
end
end

/- DupCoordBase -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupAxis.Frame

variable {m : Single} (f : Frame m)

private theorem small_pos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin

private theorem tend_mul (a : ℝ) :
    Tendsto (fun c : ℝ => c*a) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using ht.mul (tendsto_const_nhds (x := a))

private theorem max_sub_right_rel (a b : ℝ) : max a b - b = rel (a-b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, sub_self, rel_of_nonpos (sub_nonpos.mpr h)]
  · rw [max_eq_left h, rel_of_nonneg (sub_nonneg.mpr h)]

theorem coord_clip (hv : f.V.Coord) (s t : ℝ) :
    rel (s + 2*f.V.q - max |s| |t|) = f.β + psi (m.v.E (f.x s t 0 1)) 1 := by
  have he := f.oddV s t 1
  rw [hv.1, zero_mul, mul_one, max_eq_right hv.2.le, min_eq_left hv.2.le,
    mul_zero, sub_zero, max_comm (-s) s, ← abs_eq_max_neg, mul_one] at he
  have hm : max (max (s+2*f.V.q) (-s)) |t| = max (s+2*f.V.q) (max |s| |t|) := by
    rw [show |s| = max s (-s) from abs_eq_max_neg, ← max_assoc (s+2*f.V.q) (max s (-s)),
      ← max_assoc (s+2*f.V.q) s, max_eq_left (show s ≤ s+2*f.V.q by linarith only [hv.2])]
  rwa [hm, max_sub_right_rel] at he

theorem coord_center_eq (hv : f.V.Coord) :
    2*f.V.q = f.β + psi (m.v.E (f.x 0 0 0 1)) 1 := by
  have h := f.coord_clip hv 0 0
  rwa [abs_zero, max_self, zero_add, sub_zero,
    rel_of_nonneg (by linarith only [hv.2])] at h

private theorem coord_corner_eq (hv : f.V.Coord) :
    psi (m.v.E (f.x (-f.V.q) (-f.V.q) 0 1)) 1 = -f.β := by
  have h := f.coord_clip hv (-f.V.q) (-f.V.q)
  rw [abs_neg, abs_of_pos hv.2, max_self, rel_of_nonpos (by linarith)] at h
  linarith only [h]

private theorem coord_shift (s t u v s' t' r : ℝ) :
    f.x s t u v + r • f.x s' t' 0 0 = f.x (s+r*s') (t+r*t') u v := by
  rw [← f.x_smul, ← f.x_add]
  simp

private theorem coord_slope (hv : f.V.Coord) (hi : |f.β| < 1) {D : X → ℝ}
    (hj : Jet m.v.E (f.x (-f.V.q) (-f.V.q) 0 1) D) (s t : ℝ) :
    D (f.x s t 0 0) = rel (s + min s t) := by
  let q := f.V.q
  let a := rel (s + min s t)
  let z := f.x (-q) (-q) 0 1
  have hz : psi (m.v.E z) 1 = -f.β := f.coord_corner_eq hv
  have hz' : m.v.E z = -f.β := by
    rw [← hz, psi_inner (show |psi (m.v.E z) 1| < 1 by rw [hz, abs_neg]; exact hi)]
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, |r*a-f.β| < 1 := by
    have ht : Tendsto (fun r : ℝ => |r*a-f.β|) (𝓝[>] 0) (𝓝 |0-f.β|) :=
      ((tend_mul a).sub tendsto_const_nhds).abs
    exact ht.eventually_lt_const (by simpa using hi)
  obtain ⟨r, hr, hr₁, hr₂, hh', hj'⟩ :=
    (small_pos.and (((tend_mul s).eventually_lt_const hv.2).and
      (((tend_mul t).eventually_lt_const hv.2).and (hh.and (hj (f.x s t 0 0)))))).exists
  have hmax : max |-q+r*s| |-q+r*t| = q-r*min s t := by
    rw [abs_of_nonpos (by linarith only [hr₁]), abs_of_nonpos (by linarith only [hr₂])]
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_left (by linarith only [mul_le_mul_of_nonneg_left h hr.le])]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith only [mul_le_mul_of_nonneg_left h hr.le])]
      ring
  have hrA : rel (-q+r*s + 2*f.V.q - max |-q+r*s| |-q+r*t|) = r*a := by
    rw [hmax, show -q+r*s + 2*f.V.q - (q-r*min s t) = r * (s + min s t) by dsimp [q]; ring]
    unfold a rel
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
  have hc := f.coord_clip hv (-q+r*s) (-q+r*t)
  rw [hrA, ← f.coord_shift] at hc
  change r*a = f.β + psi (m.v.E (z + r • f.x s t 0 0)) 1 at hc
  have hi' : |psi (m.v.E (z + r • f.x s t 0 0)) 1| < 1 := by
    rwa [show psi (m.v.E (z + r • f.x s t 0 0)) 1 = r*a-f.β by linarith only [hc]]
  change m.v.E (z + r • f.x s t 0 0) = m.v.E z + r * D (f.x s t 0 0) at hj'
  rw [psi_inner hi', hj', hz'] at hc
  exact mul_left_cancel₀ hr.ne' (show r * D (f.x s t 0 0) = r*a by linarith only [hc])

private theorem coord_exclude (hv : f.V.Coord) (hi : |f.β| < 1) : False := by
  obtain ⟨D, hj, hd⟩ := m.v.E_shallow.jet (f.x (-f.V.q) (-f.V.q) 0 1)
  obtain ⟨p, hp⟩ := hd.odd
  have he (s t : ℝ) :
      p (f.x s t 0 0) = rel (s + min s t) - rel (-s + min (-s) (-t)) := by
    rw [← hp, f.coord_slope hv hi hj, f.x_neg, neg_zero, f.coord_slope hv hi hj]
  have h₁ := he 1 0
  have h₂ := he 0 1
  have h₃ := he 1 1
  have hadd : f.x 1 1 0 0 = f.x 1 0 0 0 + f.x 0 1 0 0 := by rw [← f.x_add]; norm_num
  rw [hadd, map_add] at h₃
  norm_num [rel] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃]

/-- The lower plateau on a coordinate axis is at the bottom clipping value. -/
theorem coord_bounds (hv : f.V.Coord) : f.V.q ≤ 1 ∧ f.β = 1 := by
  have hlo := neg_le_psi (m.v.E (f.x (-f.V.q) (-f.V.q) 0 1)) 1
  rw [abs_one, f.coord_corner_eq hv] at hlo
  have hhi := psi_le (m.v.E (f.x 0 0 0 1)) 1
  rw [abs_one] at hhi
  have he := f.coord_center_eq hv
  constructor
  · linarith only [hlo, hhi, he]
  by_contra hn
  apply f.coord_exclude hv
  rw [abs_lt]
  exact ⟨by linarith only [hhi, he, hv.2], lt_of_le_of_ne (by linarith only [hlo]) hn⟩

theorem coord_V_axis (hv : f.V.Coord) :
    f.x 0 0 0 1 = (2*f.V.q) • e5 (f.π 4) := by
  apply f.ext <;> simp [x, y, point, hv.1, e5]

theorem coord_U_axis :
    f.x 0 0 1 0 = (2*f.U.p) • e5 (f.π 0) + (2*f.U.q) • e5 (f.π 4) := by
  apply f.ext <;> simp [x, y, point, e5]

theorem coord_u_b (hv : f.V.Coord) : m.u.b (e5 (f.π 4)) = 0 := by
  have h := f.hu 0 0 0 1
  rw [f.coord_V_axis hv, map_smul, smul_eq_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left (mul_pos (by norm_num) hv.2).ne'
  rw [m.u.half_apply, m.u.signedB_apply] at hz
  rcases m.u.sign with hs | hs <;> rw [hs] at hz <;> linarith only [hz]

theorem coord_v_zero (hv : f.V.Coord) (hu : |f.U.p| ≤ 1) :
    m.v.g (e5 (f.π 4)) = 0 ∨ m.v.g (-e5 (f.π 4)) = 0 := by
  by_contra! hn
  obtain ⟨π, hp⟩ := m.axis_rigid_of_b _ (f.coord_u_b hv) hn.1 hn.2
  have h₁ := hp.b_abs (j := f.π 0) (by simp)
  have h₂ := f.hu 0 0 1 0
  rw [f.coord_U_axis, m.u.half_apply, m.u.signedB_apply, hp.sign, one_mul,
    map_add, map_smul, map_smul, f.coord_u_b hv, smul_zero, add_zero, smul_eq_mul] at h₂
  have he : f.U.p * m.u.b (e5 (f.π 0)) = 1 := by linarith only [h₂]
  have ha := congrArg abs he
  rw [abs_mul, h₁, abs_one] at ha
  linarith only [ha, hu]

theorem coord_scale (hv : f.V.Coord) (hu : |f.U.p| ≤ 1) :
    f.V.q = 1 ∧ m.v.E (f.x 0 0 0 1) = 1 := by
  have hp : 0 < 2*f.V.q := mul_pos (by norm_num) hv.2
  have hzero : m.v.g (f.x 0 0 0 1) = 0 ∨ m.v.g (-f.x 0 0 0 1) = 0 := by
    rw [f.coord_V_axis hv, ← smul_neg, m.v.sh.hom hp.le, m.v.sh.hom hp.le]
    rcases f.coord_v_zero hv hu with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr (by rw [h, mul_zero])
  rw [m.v.g_eq, m.v.g_neg_eq, f.hv] at hzero
  have hE : m.v.E (f.x 0 0 0 1) = 1 ∨ m.v.E (f.x 0 0 0 1) = -1 := by
    rcases m.v.sign with hs | hs <;> rw [hs] at hzero <;> rcases hzero with h | h
    · exact Or.inr (by linarith only [h])
    · exact Or.inl (by linarith only [h])
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  have he := f.coord_center_eq hv
  rw [(f.coord_bounds hv).2] at he
  rcases hE with h | h
  · rw [h, psi_of_ge zero_le_one le_rfl] at he
    exact ⟨by linarith only [he], h⟩
  · rw [h, psi_of_le zero_le_one le_rfl] at he
    exact False.elim (by linarith only [he, hp])

theorem coord_negative_sign (hv : f.V.Coord) (hu : |f.U.p| ≤ 1) (hs : m.v.s = -1) :
    m.v.g (e5 (f.π 4)) = 0 ∧ m.v.g (-e5 (f.π 4)) ≠ 0 := by
  have he := (f.coord_scale hv hu).2
  have h₁ := m.v.g_eq (f.x 0 0 0 1)
  have h₂ := m.v.g_neg_eq (f.x 0 0 0 1)
  rw [he, hs, f.hv, f.coord_V_axis hv, m.v.sh.hom (mul_nonneg (by norm_num) hv.2.le)] at h₁
  rw [he, hs, f.hv, f.coord_V_axis hv, ← smul_neg,
    m.v.sh.hom (mul_nonneg (by norm_num) hv.2.le)] at h₂
  rw [(f.coord_scale hv hu).1] at h₁ h₂
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem coord_v_slope (hv : f.V.Coord) (hu : |f.U.p| ≤ 1) (hs : m.v.s = -1)
    {G : X → ℝ} (hg : Jet m.v.g (e5 (f.π 4)) G) {s t : ℝ} (hi : s < max |s| |t|) :
    G (f.x s t 0 0) = s - max |s| |t| := by
  let D := max |s| |t|
  have ht := (tend_mul (2*(s-D))).eventually_const_lt (show (-2:ℝ) < 0 by norm_num)
  obtain ⟨c, hc, ht', hg'⟩ := (small_pos.and (ht.and (hg (f.x s t 0 0)))).exists
  have hc' : 0 < 2*c := by linarith only [hc]
  have hD : max |2*c*s| |2*c*t| = (2*c)*D := by
    rw [abs_mul (2*c) s, abs_mul (2*c) t, abs_of_pos hc', mul_max_of_nonneg _ _ hc'.le]
  have hsmall : 0 < 2*c*s + 2 - 2*c*D := by linarith only [ht']
  have hbig : 2*c*s + 2 - 2*c*D < 2 := by
    change s < D at hi
    linarith only [mul_lt_mul_of_pos_left hi hc']
  let y := f.x (2*c*s) (2*c*t) 0 1
  have he := f.coord_clip hv (2*c*s) (2*c*t)
  rw [(f.coord_scale hv hu).1, (f.coord_bounds hv).2, mul_one, hD,
    rel_of_nonneg hsmall.le] at he
  have hpsi : |psi (m.v.E y) 1| < 1 := by
    change |psi (m.v.E (f.x (2*c*s) (2*c*t) 0 1)) 1| < 1
    rw [abs_lt]
    constructor <;> linarith only [he, hsmall, hbig]
  rw [psi_inner hpsi] at he
  have hstep : y = (2:ℝ) • (e5 (f.π 4) + c • f.x s t 0 0) := by
    have hbase := f.coord_V_axis hv
    rw [(f.coord_scale hv hu).1, mul_one] at hbase
    rw [smul_add, ← hbase, smul_smul, ← f.x_smul, ← f.x_add]
    simp [y]
  have hy : m.v.g y = 2*c*(s-D) := by
    rw [m.v.g_eq, hs, show m.v.half y = 1 from f.hv _ _ _ _]
    change 2*c*s + 2 - 2*c*D = 1 + m.v.E y at he
    linarith only [he]
  rw [hstep, m.v.sh.hom (by norm_num : (0:ℝ) ≤ 2), hg', (f.coord_negative_sign hv hu hs).1] at hy
  exact mul_left_cancel₀ hc'.ne' (show 2*c * G (f.x s t 0 0) = 2*c*(s-D) by linarith only [hy])

theorem coord_u_jet (hv : f.V.Coord) (hn : m.v.g (-e5 (f.π 4)) ≠ 0) :
    m.u.g (e5 (f.π 4)) = 0 ∧ m.u.s = 1 ∧ ∃ π, Jet m.u.g (e5 (f.π 4))
      (fun x => m.u.b x + pairDiff π (-(drop5 (f.π 4) x))) := by
  have hn' := (m.axis_zero _).resolve_right hn
  have hb := f.coord_u_b hv
  have h₀ : m.u.g (e5 (f.π 4)) = 0 := by
    rw [m.u.b_apply, hn', sub_zero] at hb
    exact hb
  obtain ⟨H, A, B, hu⟩ := m.u.sh.axis_pair (f.π 4)
  obtain ⟨hs, π, hπ⟩ := m.axis_negative hu hn
  have he : (fun x => H x + A x + B x) =
      (fun x => m.u.b (insert5 (f.π 4) x) + pairDiff π (-x)) := by
    funext x
    rw [m.u.b_apply, hu.odd, ← hπ, hu.even, map_neg, map_neg]
    ring
  have hp := hu.pos
  rw [he] at hp
  have hj := m.u.sh.jet_recover h₀ hp
  refine ⟨h₀, hs, π, ?_⟩
  simpa only [insert5_drop5, map_sub, map_smul, hb, smul_zero, sub_zero] using hj

end MaxFive.DupAxis.Frame
end
end

/- DupCoordGerm -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupAxis

def coordSample (a s t r : ℝ) : X4 := ![s + 2*(a*r), -s, t, -t]

def coordGap (π : Equiv.Perm (Fin 4)) (a s t r : ℝ) :=
  rel (2*r + pairDiff π (-coordSample a s t r)) -
  rel (-(2*r) + pairDiff π (coordSample a s t r))

namespace Frame

variable {m : Single} (f : Frame m)

private theorem drop_perm :
    ∃ ρ : Equiv.Perm (Fin 4), ∀ j : Fin 4, (f.π 4).succAbove (ρ j) = f.π j.castSucc := by
  have hex (j : Fin 4) : ∃ k : Fin 4, (f.π 4).succAbove k = f.π j.castSucc :=
    Fin.exists_succAbove_eq (f.π.injective.ne (Fin.castSucc_lt_last j).ne)
  choose p hp using hex
  have hi : Function.Injective p := by
    intro i j h
    have he := hp i
    rw [h, hp j] at he
    exact Fin.castSucc_injective _ (f.π.injective he.symm)
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi, rfl⟩), hp⟩

private theorem coord_pair (σ : Equiv.Perm (Fin 4)) :
    ∃ π : Equiv.Perm (Fin 4), ∀ s t r : ℝ,
      pairDiff σ (drop5 (f.π 4) (f.x s t r 0)) = pairDiff π (coordSample f.U.p s t r) ∧
      pairDiff σ (-(drop5 (f.π 4) (f.x s t r 0))) = pairDiff π (-coordSample f.U.p s t r) := by
  obtain ⟨ρ, hρ⟩ := f.drop_perm
  refine ⟨σ.trans ρ.symm, fun s t r => ?_⟩
  have he (j : Fin 4) : drop5 (f.π 4) (f.x s t r 0) (σ j) =
      coordSample f.U.p s t r ((σ.trans ρ.symm) j) := by
    rw [Equiv.trans_apply]
    generalize hk : ρ.symm (σ j) = k
    have hm : ρ k = σ j := by rw [← hk, Equiv.apply_symm_apply]
    rw [drop5_apply, ← hm, hρ]
    fin_cases k <;> simp [coordSample, x, y, point]
  constructor <;> simp only [pairDiff, Pi.neg_apply, he]

private theorem coord_inactive (hv : f.V.Coord) (hu : |f.U.p| ≤ 1) (hs : m.v.s = -1)
    {G : X → ℝ} (hg : Jet m.v.g (e5 (f.π 4)) G) (s t : ℝ) (hi : s < max |s| |t|) :
    ∀ᶠ r : ℝ in 𝓝 0, G (f.x s t r 0) < 0 := by
  have ht : Tendsto (fun r : ℝ => f.x s t r 0) (𝓝 0) (𝓝 (f.x s t 0 0)) := by
    have h (r : ℝ) : f.x s t r 0 = f.x s t 0 0 + r • f.x 0 0 1 0 := by
      rw [← f.x_smul, ← f.x_add]
      simp
    rw [show (fun r : ℝ => f.x s t r 0) = _ from funext h]
    simpa using (tendsto_const_nhds (x := f.x s t 0 0)).add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := f.x 0 0 1 0)))
  have h₀ : G (f.x s t 0 0) < 0 := by
    rw [f.coord_v_slope hv hu hs hg hi]
    exact sub_neg.mpr hi
  exact ((m.v.sh.of_jet hg).cont.continuousAt.tendsto.comp ht).eventually_lt_const h₀

/-- At the positive endpoint both rectifiers vanish at the base point.
The negative endpoint pairs the other four coordinates. -/
private theorem coord_germ (hv : f.V.Coord) (hu : |f.U.p| ≤ 1) (hs : m.v.s = -1) :
    ∃ (π : Equiv.Perm (Fin 4)) (L : Form X) (G : X → ℝ),
      Jet m.v.g (e5 (f.π 4)) G ∧
      ∀ s t r : ℝ, coordGap π f.U.p s t r = L (f.x s t r 0) + relOdd G (f.x s t r 0) := by
  obtain ⟨hp, hn⟩ := f.coord_negative_sign hv hu hs
  obtain ⟨hz, hsign, σ, hj⟩ := f.coord_u_jet hv hn
  obtain ⟨G, hg, _⟩ := m.v.sh.jet (e5 (f.π 4))
  obtain ⟨L, hL⟩ := m.zero_germs (Jet.peak5_e (f.π 4)) hj hg hz hp
  obtain ⟨π, hπ⟩ := f.coord_pair σ
  refine ⟨π, (2:ℝ) • (LinearMap.proj (f.π 4) : Form X) - L, G, hg, fun s t r => ?_⟩
  have hb : m.u.b (f.x s t r 0) = 2*r := by
    have h := f.hu s t r 0
    rw [m.u.half_apply, m.u.signedB_apply, hsign] at h
    linarith only [h]
  have e := hL (f.x s t r 0)
  rw [hsign, hs, one_mul, neg_one_mul, relOdd, map_neg, map_neg, neg_neg,
    hb, (hπ s t r).1, (hπ s t r).2, Pi.neg_apply] at e
  rw [coordGap, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]
  linarith only [e]

/-- Opposite transverse perturbations cancel the common linear term.
At the second test point only one side of the rectifier is needed. -/
theorem coord_test (hv : f.V.Coord) (hu : |f.U.p| ≤ 1) (hs : m.v.s = -1) :
    ∃ π : Equiv.Perm (Fin 4), ∀ t : ℝ, |t| = 2 → ∀ᶠ r : ℝ in 𝓝 0,
      coordGap π f.U.p 0 t (-r) + coordGap π f.U.p (-1) 0 r ≤ coordGap π f.U.p (-1) t 0 := by
  obtain ⟨π, L, G, hg, hgap⟩ := f.coord_germ hv hu hs
  refine ⟨π, fun t ht => ?_⟩
  have inactive := f.coord_inactive hv hu hs hg
  have hc : relOdd G (f.x (-1) t 0 0) = 0 := by
    have h₁ := (inactive (-1) t (by rw [ht]; norm_num)).self_of_nhds
    have h₂ := (inactive 1 (-t) (by rw [abs_neg, ht]; norm_num)).self_of_nhds
    rw [relOdd, f.x_neg, neg_neg, neg_zero, rel_of_nonpos h₁.le, rel_of_nonpos h₂.le, sub_zero]
  have hn : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  filter_upwards [hn.eventually (inactive 0 t (by rw [ht]; norm_num)),
    inactive 0 (-t) (by rw [abs_neg, ht]; norm_num), inactive (-1) 0 (by norm_num)]
    with r h₁ h₂ h₃
  have hadd : f.x (-1) t 0 0 = f.x 0 t (-r) 0 + f.x (-1) 0 r 0 := by
    rw [← f.x_add]
    simp
  have hp : relOdd G (f.x 0 t (-r) 0) = 0 := by
    rw [relOdd, f.x_neg, neg_zero, neg_neg, rel_of_nonpos h₁.le, rel_of_nonpos h₂.le, sub_zero]
  have hq : relOdd G (f.x (-1) 0 r 0) ≤ 0 := by
    rw [relOdd, rel_of_nonpos h₃.le]
    exact sub_nonpos.mpr (rel_nonneg _)
  rw [hgap, hgap, hgap, hc, hp, hadd, map_add]
  linarith only [hq]

end Frame
end MaxFive.DupAxis
end
end

/- JetPeakCases -/
section
noncomputable section
namespace MaxFive

private lemma order_pair (i j : Fin 4) (h : i ≠ j) :
    ∃ a b : Fin 4, a < b ∧ (a = i ∨ a = j) ∧ (b = i ∨ b = j) ∧
      ∀ x : X4, max (x i) (x j) = max (x a) (x b) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨i, j, h, Or.inl rfl, Or.inr rfl, fun _ => rfl⟩
  · exact ⟨j, i, h, Or.inr rfl, Or.inl rfl, fun _ => max_comm _ _⟩

private lemma lower_pair_cases {a b c d : Fin 4} (hab : a < b) (hcd : c < d)
    (hac : a < c) (hbc : b ≠ c) (hbd : b ≠ d) :
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨
    (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 2) := by
  have h : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases h with rfl | rfl | rfl
  · left; omega
  · right; left; omega
  · right; right; omega

private lemma ordered_pair_cases {a b c d : Fin 4} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨
    (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 2) ∨
    (c = 0 ∧ d = 1 ∧ a = 2 ∧ b = 3) ∨
    (c = 0 ∧ d = 2 ∧ a = 1 ∧ b = 3) ∨
    (c = 0 ∧ d = 3 ∧ a = 1 ∧ b = 2) := by
  rcases lt_or_gt_of_ne hac with h | h
  · rcases lower_pair_cases hab hcd h hbc hbd with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr (lower_pair_cases hcd hab h had.symm hbd.symm)))

theorem pairDiff_cases (π : Equiv.Perm (Fin 4)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ((∀ x, pairDiff π x = ε * (max (x 0) (x 1) - max (x 2) (x 3))) ∨
       (∀ x, pairDiff π x = ε * (max (x 0) (x 2) - max (x 1) (x 3))) ∨
       (∀ x, pairDiff π x = ε * (max (x 0) (x 3) - max (x 1) (x 2)))) := by
  obtain ⟨a, b, hab, ha, hb, h₁⟩ := order_pair (π 0) (π 1) (by simp)
  obtain ⟨c, d, hcd, hc, hd, h₂⟩ := order_pair (π 2) (π 3) (by simp)
  have ne {i j : Fin 4} (hi : i = π 0 ∨ i = π 1) (hj : j = π 2 ∨ j = π 3) : i ≠ j := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
  have h (x : X4) : pairDiff π x = max (x a) (x b) - max (x c) (x d) := by
    rw [pairDiff, h₁, h₂]
  rcases ordered_pair_cases hab hcd (ne ha hc) (ne ha hd) (ne hb hc) (ne hb hd) with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨1, Or.inl rfl, Or.inl (fun x => by rw [h, one_mul])⟩
  · exact ⟨1, Or.inl rfl, Or.inr (Or.inl (fun x => by rw [h, one_mul]))⟩
  · exact ⟨1, Or.inl rfl, Or.inr (Or.inr (fun x => by rw [h, one_mul]))⟩
  · exact ⟨-1, Or.inr rfl, Or.inl (fun x => by rw [h, neg_one_mul, neg_sub])⟩
  · exact ⟨-1, Or.inr rfl, Or.inr (Or.inl (fun x => by rw [h, neg_one_mul, neg_sub]))⟩
  · exact ⟨-1, Or.inr rfl, Or.inr (Or.inr (fun x => by rw [h, neg_one_mul, neg_sub]))⟩

end MaxFive
end
end

/- DupCoordTest -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupAxis

private def straight (ε s t d r : ℝ) :=
  rel (2*r + ε * (max (-(s + 2*d)) s - max (-t) t)) -
  rel (-(2*r) + ε * (max (s + 2*d) (-s) - max t (-t)))

private def cross (ε s t d r : ℝ) :=
  rel (2*r + ε * (max (-(s + 2*d)) (-t) - max s t)) -
  rel (-(2*r) + ε * (max (s + 2*d) t - max (-s) (-t)))

private def three (F : ℝ → ℝ → ℝ → ℝ → ℝ) (d r : ℝ) :=
  F 0 2 (-d) (-r) + F (-1) 0 d r - F (-1) 2 0 0

private theorem straight_at (ε d r : ℝ) (hd : |d| < 1/8) :
    three (straight ε) d r =
    rel (-(2*r) + ε * (max (2*d) 0 - 2)) - rel (2*r + ε * (max (-(2*d)) 0 - 2)) +
      (rel (2*r + ε * (1-2*d)) - rel (-(2*r) + ε)) := by
  have hu := (abs_lt.mp hd).2
  have h₁ : max (-(2*d)+1) (-1) = 1-2*d := by rw [max_eq_left (by linarith)]; ring
  have h₂ : max (-1+2*d) 1 = 1 := max_eq_right (by linarith)
  norm_num [three, straight, h₁, h₂]

private theorem cross_at (ε d r : ℝ) (hd : |d| < 1/8) :
    three (cross ε) d r =
      rel (-(2*r) + ε * (2*d-2)) - rel (2*r + ε * 2) +
      (rel (2*r + ε * (1-2*d)) - rel (-(2*r) + ε * (-1))) -
      (rel (-ε) - rel ε) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  have h₁ : max (-(2*d)+1) 0 = 1-2*d := by rw [max_eq_left (by linarith)]; ring
  have h₂ : max (-1+2*d) 0 = 0 := max_eq_right (by linarith)
  have h₃ : max (2*d) (-2) = 2*d := max_eq_left (by linarith)
  have h₄ : max (-(2*d)) 2 = 2 := max_eq_right (by linarith)
  norm_num [three, cross, h₁, h₂, h₃, h₄]

private theorem straight_slope {ε d r : ℝ} (hs : ε = 1 ∨ ε = -1)
    (hd : |d| < 1/8) (hr : |r| < 1/8) :
    three (straight ε) d r = 4*ε*r - 2*d := by
  rw [straight_at ε d r hd]
  obtain ⟨hd₁, hd₂⟩ := abs_lt.mp hd
  obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr
  have h₁ : max (2*d) 0 < 1 := max_lt (by linarith) zero_lt_one
  have h₂ : max (-(2*d)) 0 < 1 := max_lt (by linarith) zero_lt_one
  rcases hs with rfl | rfl
  · rw [rel_of_nonpos (by linarith), rel_of_nonpos (by linarith),
      rel_of_nonneg (by linarith), rel_of_nonneg (by linarith)]
    ring
  · rw [rel_of_nonneg (by linarith), rel_of_nonneg (by linarith),
      rel_of_nonpos (by linarith), rel_of_nonpos (by linarith)]
    have he : max (2*d) 0 - max (-(2*d)) 0 = 2*d := by
      rw [max_comm (2*d), max_comm (-(2*d))]
      exact rel_sub_neg (2*d)
    linarith only [he]

private theorem cross_slope {ε d r : ℝ} (hs : ε = 1 ∨ ε = -1)
    (hd : |d| < 1/8) (hr : |r| < 1/8) :
    three (cross ε) d r = -2*d := by
  rw [cross_at ε d r hd]
  obtain ⟨hd₁, hd₂⟩ := abs_lt.mp hd
  obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr
  rcases hs with rfl | rfl
  · rw [rel_of_nonpos (by linarith), rel_of_nonneg (by linarith),
      rel_of_nonneg (by linarith), rel_of_nonpos (by linarith),
      rel_of_nonpos (by norm_num), rel_of_nonneg (by norm_num)]
    ring
  · rw [rel_of_nonneg (by linarith), rel_of_nonpos (by linarith),
      rel_of_nonpos (by linarith), rel_of_nonneg (by linarith),
      rel_of_nonneg (by norm_num), rel_of_nonpos (by norm_num)]
    ring

private theorem zero_slope {a b : ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ᶠ r : ℝ in 𝓝 0, three F (a*r) r ≤ 0)
    (hval : ∀ r : ℝ, |a*r| < 1/8 → |r| < 1/8 → three F (a*r) r = b*r) :
    b = 0 := by
  have hr₀ : ∀ᶠ r : ℝ in 𝓝 0, |r| < 1/8 :=
    continuous_abs.continuousAt.eventually (eventually_lt_nhds (by norm_num))
  have hd₀ : ∀ᶠ r : ℝ in 𝓝 0, |a*r| < 1/8 :=
    (continuous_const.mul continuous_id).abs.continuousAt.eventually
      (eventually_lt_nhds (by norm_num))
  have he : ∀ᶠ r : ℝ in 𝓝 0, b*r ≤ 0 := by
    filter_upwards [h, hd₀, hr₀] with r hr hd hsmall
    rwa [hval r hd hsmall] at hr
  have hn : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, h₁, h₂⟩ :=
    (hp.and ((he.and (hn.eventually he)).filter_mono nhdsWithin_le_nhds)).exists
  have hz : b*r = 0 := by linarith only [h₁, h₂]
  exact (mul_eq_zero.mp hz).resolve_right hr.ne'

/-- For a straight pairing the odd slope mismatch is 4ε - 2a, and for a
cross pairing it is -2a. Neither can vanish in the admissible range. -/
theorem coord_test_impossible {a : ℝ} (ha : a ≠ 0) (hb : |a| ≤ 1)
    (π : Equiv.Perm (Fin 4)) (h : ∀ t : ℝ, |t| = 2 → ∀ᶠ r : ℝ in 𝓝 0,
      coordGap π a 0 t (-r) + coordGap π a (-1) 0 r ≤ coordGap π a (-1) t 0) : False := by
  obtain ⟨ε, hs, hπ⟩ := pairDiff_cases π
  have ht (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) (habs : |t| = 2)
      (he : ∀ s u r : ℝ, coordGap π a s (t/2*u) r = F s u (a*r) r) :
      ∀ᶠ r : ℝ in 𝓝 0, three F (a*r) r ≤ 0 := by
    filter_upwards [h t habs] with r hr
    have h₁ := he 0 2 (-r)
    have h₂ := he (-1) 0 r
    have h₃ := he (-1) 2 0
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_neg] at h₁
    rw [mul_zero] at h₂
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_zero] at h₃
    rw [h₁, h₂, h₃] at hr
    exact sub_nonpos.mpr hr
  have hc (t : ℝ) (habs : |t| = 2)
      (he : ∀ s u r : ℝ, coordGap π a s (t/2*u) r = cross ε s u (a*r) r) : False := by
    have hz := zero_slope (b := -2*a) (ht _ t habs he) (fun r hd hr => by
      rw [cross_slope hs hd hr]; ring)
    exact ha (by linarith only [hz])
  rcases hπ with h₁ | h₂ | h₃
  · have he (s u r : ℝ) : coordGap π a s (2/2*u) r = straight ε s u (a*r) r := by
      norm_num [coordGap, coordSample, h₁, straight]
    have hz := zero_slope (b := 4*ε-2*a) (ht _ 2 (by norm_num) he) (fun r hd hr => by
      rw [straight_slope hs hd hr]; ring)
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    rcases hs with h | h <;> linarith only [hl, hu, h, hz]
  · exact hc 2 (by norm_num) (fun s u r => by norm_num [coordGap, coordSample, h₂, cross])
  · exact hc (-2) (by norm_num) (fun s u r => by norm_num [coordGap, coordSample, h₃, cross])

end MaxFive.DupAxis
end
end

/- DupCoord -/
section
noncomputable section
namespace MaxFive.DupAxis.Frame

variable {m : Single} (f : Frame m)

/-- A coordinate axis with the normalized transverse bound has unit scale,
positive output sign and unit center coefficient. -/
theorem coord_rigid (hv : f.V.Coord) (hu : |f.U.p| ≤ 1) :
    f.V.q = 1 ∧ m.v.s = 1 ∧ f.β = 1 := by
  refine ⟨(f.coord_scale hv hu).1, ?_, (f.coord_bounds hv).2⟩
  rcases m.v.sign with hs | hs
  · exact hs
  have hp : f.U.p ≠ 0 := by
    intro h
    exact f.det (by rw [h, hv.1]; ring)
  obtain ⟨π, hπ⟩ := f.coord_test hv hu hs
  exact (coord_test_impossible hp hu π hπ).elim

theorem coord_rigid_left (hu : f.U.Coord) (hv : |f.V.p| ≤ 1) :
    f.U.q = 1 ∧ m.u.s = 1 ∧ f.α = 1 := by
  have h := f.swap.coord_rigid hu hv
  rw [f.swap_β] at h
  exact h

theorem coord_rigid_rev (hv : f.V.CoordRev) (hu : |f.U.q| ≤ 1) :
    f.V.p = 1 ∧ m.v.s = 1 ∧ f.β = 1 := by
  have h := f.reflect.coord_rigid ⟨hv.2, hv.1⟩ hu
  rw [f.reflect_β] at h
  exact h

theorem coord_rigid_both (hu : f.U.Coord) (hv : f.V.CoordRev) :
    (f.U.q = 1 ∧ m.u.s = 1 ∧ f.α = 1) ∧
    (f.V.p = 1 ∧ m.v.s = 1 ∧ f.β = 1) := by
  have hU : f.U.q ≤ 1 := (f.swap.coord_bounds hu).1
  have hV : f.V.p ≤ 1 := (f.reflect.coord_bounds ⟨hv.2, hv.1⟩).1
  exact ⟨f.coord_rigid_left hu (by rw [abs_of_pos hv.1]; exact hV),
    f.coord_rigid_rev hv (by rw [abs_of_pos hu.2]; exact hU)⟩

end MaxFive.DupAxis.Frame
end
end

/- DupEqualExtend -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupEqual

def width (z : DupEqual.Slice) : ℝ := max |z 1| |z 2| - z 1

theorem width_cont : Continuous width :=
  ((continuous_apply 1).abs.max (continuous_apply 2).abs).sub (continuous_apply 1)

theorem width_nonneg (z : DupEqual.Slice) : 0 ≤ width z :=
  sub_nonneg.mpr ((le_abs_self _).trans (le_max_left _ _))

private theorem escape (l : Form DupEqual.Slice) :
    ∃ w, l w = 0 ∧ w 0 = 0 ∧ 0 < width w := by
  let g : DupEqual.Slice := ![0,1,0]
  let h : DupEqual.Slice := ![0,0,1]
  by_cases he : l h = 0
  · exact ⟨h,he,rfl,by norm_num [width,h]⟩
  refine ⟨-g + (l g / l h) • h, ?_, ?_, ?_⟩
  · rw [map_add,map_neg,map_smul,smul_eq_mul,div_mul_cancel₀ _ he,neg_add_cancel]
  · simp [g,h]
  · have e : (-g + (l g / l h) • h) 1 = -1 := by simp [g,h]
    unfold width
    rw [e]
    exact sub_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

private theorem meet_band (l : Form DupEqual.Slice) {x : DupEqual.Slice} (hx : l x = 0)
    (hw : width x < x 0) :
    ∃ a, l a = 0 ∧ 0 < width a ∧ width a < 2 * a 0 := by
  obtain ⟨w,hl,hw₀,hw₁⟩ := escape l
  let path := fun t : ℝ => (1-t) • x + t • w
  let g := fun t : ℝ => width (path t) - (path t) 0
  have hc : Continuous path :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg : Continuous g := (width_cont.comp hc).sub ((continuous_apply 0).comp hc)
  have hg₀ : g 0 < 0 := by simpa [g,path] using sub_neg.mpr hw
  have hg₁ : 0 < g 1 := by simpa [g,path,hw₀] using hw₁
  obtain ⟨t,⟨_,ht⟩,he⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨hg₀.le,hg₁.le⟩)
  have ht' : t < 1 := lt_of_le_of_ne ht fun h => by rw [h] at he; exact hg₁.ne' he
  have ha : 0 < (path t) 0 := by
    simpa [path,hw₀] using mul_pos (sub_pos.mpr ht') ((width_nonneg x).trans_lt hw)
  have he' : width (path t) = (path t) 0 := sub_eq_zero.mp he
  exact ⟨path t,by simp [path,hx,hl],he'.symm ▸ ha,by linarith only [ha,he']⟩

/-- The open region of strict clipping surrounds the plateau. The comparison
    along the third coordinate then fixes the value on the entire plateau. -/
theorem plateau_zero {F : DupEqual.Slice → ℝ} (hf : Shallow F)
    (hz : ∀ x : DupEqual.Slice, 0 < width x → width x < 2*x 0 → F x = 0)
    (x : DupEqual.Slice) (hx : 0 < x 0) (hw : width x = 0) : F x = 0 := by
  obtain ⟨S,L,a,h,_,_,_,hbad⟩ := hf.intrinsic_ridges
  have hreg (l : Form DupEqual.Slice) (hl : l ∈ S) (b : DupEqual.Slice) (hb : width b < b 0) : l b ≠ 0 := by
    intro he
    obtain ⟨z,hz₁,hz₂,hz₃⟩ := meet_band l he hb
    apply hbad l hl z hz₁ 0 0
    have hc : Continuous (fun y : DupEqual.Slice => 2*y 0) := continuous_const.mul (continuous_apply 0)
    filter_upwards [width_cont.continuousAt.eventually (eventually_gt_nhds hz₂),
      (width_cont.continuousAt (x := z)).eventually_lt
        (hc.continuousAt (x := z)) hz₃] with y hy hyy
    simpa using hz y hy hyy
  let y : DupEqual.Slice := ![1,0,1]
  have hs := sub_eq_zero.mp hw
  change max |x 1| |x 2| = x 1 at hs
  have hi : |x 1| ≤ x 1 := (le_max_left _ _).trans_eq hs
  have hj : |x 2| ≤ x 1 := (le_max_right _ _).trans_eq hs
  have hb (r : ℝ) (hr : 0 ≤ r) : width (x + r • y) < (x + r • y) 0 := by
    have hu := abs_add_le (x 2) r
    rw [abs_of_nonneg hr] at hu
    simp only [width, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change max |x 1 + r * 0| |x 2 + r * 1| - (x 1 + r * 0) < x 0 + r * 1
    rw [mul_zero,add_zero,mul_one,sub_lt_iff_lt_add,max_lt_iff]
    constructor <;> linarith
  have align (l : Form DupEqual.Slice) (hl : l ∈ S) : 0 ≤ l x * l y := by
    by_contra! hneg
    have hly : l y ≠ 0 := (mul_ne_zero_iff.mp hneg.ne).2
    let r := -l x / l y
    have hr : 0 < r := by
      rw [show r = -l x / l y from rfl, div_pos_iff]
      rcases mul_neg_iff.mp hneg with ⟨a,b⟩|⟨a,b⟩
      · exact .inr ⟨neg_neg_of_pos a,b⟩
      · exact .inl ⟨neg_pos.mpr a,b⟩
    apply hreg l hl (x + r • y) (hb r hr.le)
    rw [map_add,map_smul,smul_eq_mul,show r = -l x / l y from rfl,div_mul_cancel₀ _ hly, add_neg_cancel]
  let r := x 1 - x 2 + 1
  have hr : 0 < r := by unfold r; linarith only [hj,le_abs_self (x 2)]
  have hsum : F (x + r • y) = F x + r * F y := by
    rw [h,h,h,map_add,map_smul,smul_eq_mul,mul_add,Finset.mul_sum]
    have hadd (l : Form DupEqual.Slice) (hl : l ∈ S) :
        a l * |l (x + r • y)| = a l * |l x| + r * (a l * |l y|) := by
      rw [map_add,map_smul,smul_eq_mul]
      rcases mul_nonneg_iff.mp (align l hl) with ⟨hp,hq⟩|⟨hp,hq⟩
      · rw [abs_of_nonneg (add_nonneg hp (mul_nonneg hr.le hq)),abs_of_nonneg hp,abs_of_nonneg hq]
        ring
      · rw [abs_of_nonpos (add_nonpos hp (mul_nonpos_of_nonneg_of_nonpos hr.le hq)),
          abs_of_nonpos hp,abs_of_nonpos hq]
        ring
    rw [Finset.sum_congr rfl hadd,Finset.sum_add_distrib]
    ring
  have hz₀ : F y = 0 := hz _ (by norm_num [width,y]) (by norm_num [width,y])
  have hx' : 0 < width (x + r • y) := by
    unfold width
    apply sub_pos.mpr
    apply lt_of_lt_of_le _ (le_max_right _ _)
    apply lt_of_lt_of_le _ (le_abs_self _)
    simp [r,y]
    linarith
  have hx₁ := hb r hr.le
  have hz' := hz _ hx' (by linarith only [hx',hx₁])
  rw [hz₀,mul_zero,add_zero,hz'] at hsum
  exact hsum.symm

end MaxFive.DupEqual
end
end

/- DupEqualPlateau -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace DupEqual

theorem shMaxAbs {E : Type} [AddCommGroup E] [Module ℝ E] (l k : Form E) :
    Shallow (fun x => max |l x| |k x|) := by
  convert ((Shallow.ridge (l+k)).add (Shallow.ridge (l-k))).mul (1/2) using 1
  funext x
  rw [LinearMap.add_apply,LinearMap.sub_apply,← half_abs_add_sub]
  ring

theorem shWidth : Shallow width :=
  (shMaxAbs (E := DupEqual.Slice) (LinearMap.proj 1) (LinearMap.proj 2)).sub (.lin (LinearMap.proj 1 : Form DupEqual.Slice))

def FitsCoord (E : DupEqual.Slice → ℝ) : Prop := ∀ s t u : ℝ,
    max (max (s + 2 * max 0 u) (-s)) |t| - max (max (-s - 2 * min 0 u) s) |t| =
      u + psi (E ![u,s,t]) u

theorem coord_value (s t u : ℝ) :
    max (max (s + 2 * max 0 u) (-s)) |t| =
      max |s| |t| + rel (s + 2*u - max |s| |t|) := by
  have h : s + 2 * max 0 u = max s (s + 2*u) := by
    have he : max 0 (2*u) = 2 * max 0 u := by
      simpa using (mul_max_of_nonneg 0 u (show (0:ℝ) ≤ 2 by norm_num)).symm
    rw [← he,← max_add_add_left, add_zero]
  rw [h, rel,← max_add_add_left,add_zero,show max |s| |t| + (s+2*u-max |s| |t|) = s+2*u by ring,
    show |s| = max s (-s) from abs_eq_max_neg]
  ac_rfl

variable {E : DupEqual.Slice → ℝ}

theorem FitsCoord.clip (h : FitsCoord E) (x : DupEqual.Slice) (hx : 0 < x 0) :
    rel (2*x 0 - width x) = x 0 + psi (E x) (x 0) := by
  have he := h (x 1) (x 2) (x 0)
  rw [coord_value, min_eq_left hx.le,mul_zero,sub_zero,max_comm (-(x 1)),← abs_eq_max_neg,
    show ![x 0,x 1,x 2] = x by funext i; fin_cases i <;> rfl,
    show x 1+2*x 0-max |x 1| |x 2| = 2*x 0-width x by unfold width; ring] at he
  linarith only [he]

theorem FitsCoord.middle (h : FitsCoord E) (x : DupEqual.Slice)
    (h₀ : 0 < width x) (h₁ : width x < 2*x 0) : E x = x 0 - width x := by
  have hx : 0 < x 0 := by linarith only [h₀,h₁]
  have he := h.clip x hx
  rw [rel_of_nonneg (sub_nonneg.mpr h₁.le)] at he
  have hh : |psi (E x) (x 0)| < x 0 := abs_lt.mpr
    ⟨by linarith only [he,h₁],by linarith only [he,h₀]⟩
  rw [psi_inner hh] at he
  linarith only [he]

theorem FitsCoord.positive (h : FitsCoord E) (hE : Shallow E)
    (x : DupEqual.Slice) (hx : 0 < x 0) :
    E x ≤ x 0 ∧ rel (E x + x 0) = rel (2*x 0 - width x) := by
  have he := h.clip x hx
  rcases lt_or_ge (width x) (2*x 0) with hi|hi
  · have hval : E x = x 0 - width x := by
      rcases (width_nonneg x).eq_or_lt with he|he
      · apply sub_eq_zero.mp
        have hf := hE.sub ((Shallow.lin (LinearMap.proj 0 : Form DupEqual.Slice)).sub shWidth)
        exact plateau_zero hf (fun a a₀ a₁ => sub_eq_zero.mpr (h.middle a a₀ a₁)) x hx he.symm
      · exact h.middle x he hi
    rw [hval, show x 0 - width x + x 0 = 2*x 0 - width x by ring]
    exact ⟨sub_le_self _ (width_nonneg x),rfl⟩
  · rw [rel_of_nonpos (sub_nonpos.mpr hi)] at he
    have hb := (psi_eq_bot_iff (E := E x) hx).mp (by linarith only [he])
    rw [rel_of_nonpos (show E x + x 0 ≤ 0 by linarith only [hb]),rel_of_nonpos (sub_nonpos.mpr hi)]
    exact ⟨by linarith only [hb,hx],rfl⟩

theorem FitsCoord.bound (h : FitsCoord E) (hE : Shallow E) (ev : ∀ x, E (-x) = E x)
    (x : DupEqual.Slice) : E x ≤ |x 0| := by
  rcases lt_trichotomy (x 0) 0 with hx|hx|hx
  · simpa [ev,abs_of_neg hx] using (h.positive hE (-x) (by simpa using hx)).1
  · let y : DupEqual.Slice := ![1,0,0]
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hu : Tendsto (fun r : ℝ => x + r • y) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := y)))
    rw [hx,abs_zero]
    apply le_of_tendsto_of_tendsto (hE.cont.continuousAt.tendsto.comp hu) ht
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hz : (x + r • y) 0 = r := by simp [hx,y]
    exact ((h.positive hE (x+r • y) (by rw [hz]; exact hr)).1).trans_eq hz
  · rw [abs_of_pos hx]
    exact (h.positive hE x hx).1

end DupEqual

open DupEqual in
theorem dup_coord_plateau {E : (Fin 3 → ℝ) → ℝ}
    (hE : Shallow E) (ev : ∀ z, E (-z) = E z)
    (h : ∀ s t u : ℝ, max (max (s + 2 * max 0 u) (-s)) |t| -
      max (max (-s - 2 * min 0 u) s) |t| = u + psi (E ![u,s,t]) u) :
    (∀ s t u : ℝ, E ![u,s,t] ≤ |u|) ∧
    (∀ s t u : ℝ, rel (E ![u,s,t]+u) = rel (s + 2*u - max |s| |t|)) := by
  have hm : FitsCoord E := h
  refine ⟨fun s t u => hm.bound hE ev ![u,s,t],fun s t u => ?_⟩
  rcases lt_or_ge 0 u with hu|hu
  · refine (hm.positive hE ![u,s,t] hu).2.trans ?_
    congr 1
    change 2*u - (max |s| |t| - s) = _
    ring
  · have h₁ : E ![u,s,t] ≤ |u| := hm.bound hE ev ![u,s,t]
    rw [abs_of_nonpos hu] at h₁
    have h₂ : s ≤ max |s| |t| := (le_abs_self s).trans (le_max_left _ _)
    rw [rel_of_nonpos (show E ![u,s,t]+u ≤ 0 by linarith only [h₁]),
      rel_of_nonpos (show s + 2*u - max |s| |t| ≤ 0 by linarith only [h₂,hu])]

end MaxFive
end
end

/- DupMixRegion -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame
open DupMix DupStrict

variable {m : Single} (f : Frame m)

lemma mix_max (hu : f.U.Strict) (hv : f.V.Coord) (x y : ℝ) :
    2 * max (f.U.p*x + f.V.p*y) (f.U.q*x + f.V.q*y) = f.α*x+y+|x+y| := by
  obtain ⟨su,au,_⟩ := f.strict_formulaU hu
  obtain ⟨hq,_,_⟩ := f.coord_rigid hv (f.strict_boundsU hu).2.1.le
  have dif : f.U.q*x + f.V.q*y - (f.U.p*x + f.V.p*y) = x+y := by
    rw [hv.1,hq]
    linear_combination x*su
  rw [au]
  rcases le_total 0 (x+y) with h|h
  · rw [abs_of_nonneg h,max_eq_right (by linarith only [dif,h]),hq]
    rw [hv.1,hq] at dif
    linarith only [dif]
  · rw [abs_of_nonpos h,max_eq_left (by linarith only [dif,h]),hv.1]
    rw [hv.1,hq] at dif
    linarith only [dif]

lemma mix_peak {s t z : ℝ} (hu : f.U.Strict) (hv : f.V.Coord) (g : Regime s t z)
    (x y : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      peak5 (f.x s t (r*x) (r*y)) = max |s| |t| + r*(z*(f.α*x+y+|x+y|)) ∧
      peak5 (-(f.x s t (r*x) (r*y))) = max |s| |t| := by
  let a := f.U.p*x + f.V.p*y
  let b := f.U.q*x + f.V.q*y
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  filter_upwards [hr,reg_peak g (2*max a b),reg_peak g (-(2*min a b))] with r h₀ h₁ h₂
  have e : f.U.p*(r*x)+f.V.p*(r*y) = r*a := by unfold a; ring
  have d : f.U.q*(r*x)+f.V.q*(r*y) = r*b := by unfold b; ring
  rw [f.peak,f.peak_neg,e,d,← mul_max_of_nonneg _ _ h₀.le,
    ← mul_min_of_nonneg _ _ h₀.le,show 2*(r*max a b)=2*max a b*r by ring,
    show -s-2*(r*min a b) = -s+ -(2*min a b)*r by ring,← f.mix_max hu hv]
  exact ⟨h₁.1,h₂.2⟩

lemma mix_plateau (hu : f.U.Strict) (hv : f.V.Coord) (s t : ℝ) :
    m.v.E (f.x s t 0 0) ≤ 0 ∧
    ∀ y, rel (m.v.E (f.x s t 0 y) + y) = rel (s + 2*y - max |s| |t|) := by
  obtain ⟨hq,_,hb⟩ := f.coord_rigid hv (f.strict_boundsU hu).2.1.le
  have h (s t y : ℝ) : max (max (s + 2 * max 0 y) (-s)) |t| -
      max (max (-s - 2 * min 0 y) s) |t| = y + psi (m.v.E (f.mapV ![y,s,t])) y := by
    simpa only [hv.1,hq,hb,zero_mul,one_mul,f.mapV_apply] using f.oddV s t y
  obtain ⟨b,p⟩ := dup_coord_plateau (m.v.E_shallow.comp f.mapV)
    (fun z => by rw [map_neg,m.v.E_even]) h
  exact ⟨by simpa only [abs_zero,f.mapV_apply] using b s t 0,fun y => p s t y⟩

lemma mix_base_R (hu : f.U.Strict) (hv : f.V.Coord) (s t : ℝ) :
    m.R (f.x s t 0 0) = max |s| |t| := by
  have e := m.eq (f.x s t 0 0)
  rw [f.base_peak,Gate.val,Gate.val,m.u.g_eq,m.v.g_eq,f.zeroU hu,f.hu,f.hv,
    mul_zero,mul_zero,add_zero,add_zero,rel_of_nonpos (f.mix_plateau hu hv s t).1] at e
  simpa only [mul_zero,add_zero,rel,max_self] using e.symm

private lemma near_cap (b d y : ℝ) (hb : b ≤ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      psi (b+r*d) (r*y) = r*(if b = 0 then psi d y else -y) ∧
      rel (b+r*d+r*y) = r*(if b = 0 then rel (d+y) else 0) := by
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  rcases lt_or_eq_of_le hb with h|h
  · filter_upwards [(close_scalar b (d+y)).eventually_lt_const h,
      (close_scalar b (d-y)).eventually_lt_const h] with r h₁ h₂
    have p : b+r*d+r*y < 0 := by linarith only [h₁]
    have n : b+r*d-r*y < 0 := by linarith only [h₂]
    rw [ite_eq_right h.ne,ite_eq_right h.ne,rel_of_nonpos p.le,psi,
      abs_of_neg p,abs_of_neg n]
    constructor <;> ring
  · filter_upwards [hr] with r hr'
    rw [ite_eq_left h,ite_eq_left h,h,zero_add,psi_mul_of_nonneg hr'.le,← mul_add,rel_multi hr']
    exact ⟨rfl,rfl⟩

variable {s t z a b c d e : ℝ} {U V H : ℝ → ℝ → ℝ}

lemma mix_row (hu : f.U.Strict) (hv : f.V.Coord) (g : Regime s t z)
    (gu : Germ (f.pull m.u.E) U s t (2*z) c) (gv : Germ (f.pull m.v.E) V s t d e)
    (gh : Germ (f.pull m.R) H s t a b) (x y : ℝ) :
    (f.α*x+y+psi (U x y+(2*z*x+c*y)) x +
      (if m.v.E (f.x s t 0 0) = 0 then psi (V x y+(d*x+e*y)) y else -y) =
        z*(f.α*x+y+|x+y|)) ∧
    (H x y+(a*x+b*y)+m.u.s*rel (U x y+(2*z*x+c*y+m.u.s*x)) +
      (if m.v.E (f.x s t 0 0) = 0 then rel (V x y+(d*x+e*y+y)) else 0) =
        z*(f.α*x+y+|x+y|)) := by
  obtain ⟨_,hs,hb⟩ := f.coord_rigid hv (f.strict_boundsU hu).2.1.le
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,hr,eu,ev,eh,⟨ep,en⟩,h₁,h₂⟩ := (hr.and ((gu x y).and
    ((gv x y).and ((gh x y).and ((f.mix_peak hu hv g x y).and
      (near_cap _ (V x y+(d*x+e*y)) y (f.mix_plateau hu hv s t).1)))))).exists
  simp only [center,f.pull_apply,f.zeroU hu,f.mix_base_R hu hv,zero_add] at eu ev eh
  have eo := m.odd_eq (f.x s t (r*x) (r*y))
  rw [f.hc,f.hu,f.hv,eu,ev,ep,en,psi_mul_of_nonneg hr.le,h₁,hb] at eo
  have ef := m.eq (f.x s t (r*x) (r*y))
  rw [Gate.val,Gate.val,m.u.g_eq,m.v.g_eq,f.hu,f.hv,eu,ev,ep,eh,hs,one_mul,one_mul,
    show r*(U x y+(2*z*x+c*y))+m.u.s*(r*x)=r*(U x y+(2*z*x+c*y+m.u.s*x)) by ring,
    rel_multi hr,h₂,add_assoc (V x y)] at ef
  constructor
  · apply mul_left_cancel₀ hr.ne'
    linarith only [eo]
  · apply mul_left_cancel₀ hr.ne'
    linarith only [ef]

end MaxFive.DupAxis.Frame
end
end

/- DupMixCollect -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame
open DupMix DupStrict

variable {m : Single} (f : Frame m)

variable {s t a b c d e i j p q r l n : ℝ} {U V H : ℝ → ℝ → ℝ}

lemma mix_plate_germ (hu : f.U.Strict) (hv : f.V.Coord) (hs : |t| < s)
    (h : m.v.E (f.x s t 0 0) = 0)
    (gv : Germ (f.pull m.v.E) V s t d e) :
    ∀ y, rel (V 0 y + (e*y+y)) = rel (2*y) := by
  intro y
  have hs' := (abs_nonneg t).trans_lt hs
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,hr,he⟩ := (hr.and (gv 0 y)).exists
  simp only [center,f.pull_apply,h,mul_zero,zero_add] at he
  have hp := (f.mix_plateau hu hv s t).2 (r*y)
  rw [he,abs_of_pos hs',max_eq_left hs.le,
    show s+2*(r*y)-s = r*(2*y) by ring,
    show r*(V 0 y+e*y)+r*y = r*(V 0 y+(e*y+y)) by ring,rel_multi hr,rel_multi hr] at hp
  exact mul_left_cancel₀ hr.ne' hp

lemma collect_rows (hu : f.U.Strict) (hv : f.V.Coord)
    (hU : Core U) (hV : Core V) (hH : Core H)
    (hs : |t| < s) (ht : |l| < n)
    (gu : Germ (f.pull m.u.E) U s t (2*1) c)
    (gv : Germ (f.pull m.v.E) V s t d e)
    (gh : Germ (f.pull m.R) H s t a b)
    (ku : Germ (f.pull m.u.E) U l n (2*0) p)
    (kv : Germ (f.pull m.v.E) V l n q r)
    (kh : Germ (f.pull m.R) H l n i j) :
    (m.v.E (f.x s t 0 0) = 0) ∧
    DupMix.Table f.α m.u.s c d e p q r a b i j (m.v.E (f.x l n 0 0)) U V H := by
  have S := f.mix_row hu hv (Or.inl ⟨hs,rfl⟩) gu gv gh
  have T := f.mix_row hu hv (Or.inr ⟨ht,rfl⟩) ku kv kh
  have hz : m.v.E (f.x s t 0 0) = 0 := by
    by_contra hn
    have h := (S 0 1).1
    rw [ite_eq_right hn,psi_zero_right] at h
    norm_num at h
  refine ⟨hz,(f.strict_boundsU hu).1,m.u.sign,hU,hV,hH,
    (f.startU hu (Or.inl ⟨hs,rfl⟩) hU gu).1,(f.mix_plateau hu hv l n).1,
    ?_,?_,f.mix_plate_germ hu hv hs hz gv,?_,?_⟩
  · intro x y
    have hh := (S x y).1
    rw [ite_eq_left hz,mul_one,one_mul] at hh
    linarith only [hh]
  · intro x y
    simpa only [ite_eq_left hz,mul_one,one_mul] using (S x y).2
  · intro x y
    simpa only [mul_zero,zero_mul,zero_add] using (T x y).1
  · intro x y
    simpa only [mul_zero,zero_mul,zero_add] using (T x y).2

open Finset

theorem mix_tables (hu : f.U.Strict) (hv : f.V.Coord) :
    ∃ D : Finset (Form Space), ∀ s t l n : ℝ,
      GeneralPoint W D (center s t) → |t| < s →
      GeneralPoint W D (center l n) → |l| < n →
      ∃ c d e p q r a b i j U V H,
      DupMix.Table f.α m.u.s c d e p q r a b i j (m.v.E (f.x l n 0 0)) U V H ∧
      ∀ᶠ v : ℝ in 𝓝[>] 0, m.v.E (f.x s t v 0) = v * (V 1 0 + d) := by
  obtain ⟨U,A,hU,gu⟩ := germ_set (F := f.pull m.u.E) (m.u.E_shallow.comp f.xLin)
  obtain ⟨V,B,hV,gv⟩ := germ_set (F := f.pull m.v.E) (m.v.E_shallow.comp f.xLin)
  obtain ⟨H,C,hH,gh⟩ := germ_set (F := f.pull m.R) (m.sh.comp f.xLin)
  classical
  let D := A ∪ B ∪ C
  have rows (z s t : ℝ) (g : Regime s t z) (hz : GeneralPoint W D (center s t)) :
      ∃ c d e a b, Germ (f.pull m.u.E) U s t (2*z) c ∧
        Germ (f.pull m.v.E) V s t d e ∧ Germ (f.pull m.R) H s t a b := by
    obtain ⟨u,c,eu⟩ := gu s t ((hz.mono subset_union_left).mono subset_union_left)
    obtain ⟨d,e,ev⟩ := gv s t ((hz.mono subset_union_left).mono subset_union_right)
    obtain ⟨a,b,eh⟩ := gh s t (hz.mono subset_union_right)
    obtain ⟨_,rfl⟩ := f.startU hu g hU eu
    exact ⟨c,d,e,a,b,eu,ev,eh⟩
  refine ⟨D,?_⟩
  intro s t l n gs hs gt ht
  obtain ⟨c,d,e,a,b,eu,ev,eh⟩ := rows 1 s t (Or.inl ⟨hs,rfl⟩) gs
  obtain ⟨p,q,r,i,j,fu,fv,fh⟩ := rows 0 l n (Or.inr ⟨ht,rfl⟩) gt
  obtain ⟨hz,h⟩ := f.collect_rows hu hv hU hV hH hs ht eu ev eh fu fv fh
  refine ⟨c,d,e,p,q,r,a,b,i,j,U,V,H,h,?_⟩
  simpa only [center,f.pull_apply,hz,mul_zero,zero_add,add_zero,mul_one] using ev 1 0

end MaxFive.DupAxis.Frame
end
end

