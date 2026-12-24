import Conjectures.ArxivProblems.BalancedDenseHalf.Cover
import Conjectures.ArxivProblems.BalancedDenseHalf.Forms
import Conjectures.ArxivProblems.BalancedDenseHalf.Tree

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section

theorem plusBound {x y : ℝ} {m n : ℕ} (hx : |x| ≤ (m:ℝ)) (hy : |y| ≤ (n:ℝ)) :
    |x+y| ≤ ((m+n:ℕ):ℝ) := by
  rw [Nat.cast_add]
  exact (abs_add_le x y).trans (add_le_add hx hy)

namespace Accurate

variable {g : Point} {x y : Jet} {a b : ℝ}

theorem plus (hx : Accurate g x a) (hy : Accurate g y b) :
    Accurate g (x.plus y) (a+b) := by
  obtain ⟨l,q,e,u,hl,hq,hb,he,ha⟩ := hx
  obtain ⟨s,t,f,v,hs,ht,hc,hf,hd⟩ := hy
  refine ⟨l+s,q+t,e+f,u+v,?_,?_,hb.add hc,he.add hf,?_⟩
  · have h : (x.plus y).linear = x.linear + y.linear := by
      simp only [Jet.plus,Jet.linear,plusN,Nat.cast_add]
      ring
    rw [h]
    exact hl.add hs
  · have h : (x.plus y).second = x.second + y.second := by
      simp only [Jet.plus,Jet.second,plusN,Nat.cast_add]
      ring
    rw [h]
    exact hq.add ht
  · rw [ha,hd]
    simp only [Jet.plus,Jet.real,plusN,Nat.cast_add]
    ring

theorem minus (hx : Accurate g x a) (hy : Accurate g y b) :
    Accurate g (x.minus y) (a-b) := by
  obtain ⟨l,q,e,u,hl,hq,hb,he,ha⟩ := hx
  obtain ⟨s,t,f,v,hs,ht,hc,hf,hd⟩ := hy
  refine ⟨l-s,q-t,e-f,u+v,?_,?_,hb.sub hc,he.sub hf,?_⟩
  · have h : (x.minus y).linear = x.linear - y.linear := by
      simp only [Jet.minus,Jet.linear,plusN,Nat.cast_add]
      ring
    rw [h]
    exact hl.sub hs
  · have h : (x.minus y).second = x.second - y.second := by
      simp only [Jet.minus,Jet.second,plusN,Nat.cast_add]
      ring
    rw [h]
    exact hq.sub ht
  · rw [ha,hd]
    simp only [Jet.minus,Jet.real,plusN,Nat.cast_add]
    ring

theorem scale (hx : Accurate g x a) (k : ℕ) :
    Accurate g (x.scale k) (a*k) := by
  obtain ⟨l,q,e,u,hl,hq,hb,he,ha⟩ := hx
  have h : |(k:ℝ)| ≤ (k:ℝ) := by simp
  refine ⟨l*k,q*k,e*k,u*k,?_,?_,hb.scale h,he.scale h,?_⟩
  · have h : (x.scale k).linear = x.linear*k := by
      simp only [Jet.scale,Jet.linear,timesN,Nat.cast_mul]
      ring
    rw [h]
    exact hl.scale k
  · have h : (x.scale k).second = x.second*k := by
      simp only [Jet.scale,Jet.second,timesN,Nat.cast_mul]
      ring
    rw [h]
    exact hq.scale k
  · rw [ha]
    simp only [Jet.scale,Jet.real,timesN,Nat.cast_mul]
    ring

theorem mulLinear (x y : Jet) :
    (x.mul y).linear = x.linear*((y.z:ℤ)-y.y) + ((x.z:ℤ)-x.y)*y.linear := by
  simp only [Jet.mul,Jet.linear,plusN,timesN,Nat.cast_mul,Nat.cast_add]
  ring

theorem mulSecond (x y : Jet) :
    (x.mul y).second = x.second*((y.z:ℤ)-y.y) + ((x.z:ℤ)-x.y)*y.second + x.linear*y.linear := by
  simp only [Jet.mul,Jet.linear,Jet.second,plusN,timesN,Nat.cast_mul,Nat.cast_add]
  ring

theorem mulReal (x y : Jet) : (x.mul y).real = x.real*y.real := by
  simp only [Jet.mul,Jet.real,plusN,timesN,Nat.cast_mul,Nat.cast_add]
  ring

set_option maxHeartbeats 1000000 in
theorem mul (hx : Accurate g x a) (hy : Accurate g y b) :
    Accurate g (x.mul y) (a*b) := by
  obtain ⟨l,q,e,u,hl,hq,hb,he,ha⟩ := hx
  obtain ⟨s,t,f,v,hs,ht,hc,hf,hd⟩ := hy
  have h1 : |x.real| ≤ (x.magnitude:ℝ) := x.real_abs.le
  have h2 : |y.real| ≤ (y.magnitude:ℝ) := y.real_abs.le
  have h3 := plusBound (plusBound h2 hs.bounds.1) hc.bound
  have h4 := plusBound (plusBound (plusBound h1 hl.bounds.1) hb.bound) he.bound
  have h5 := plusBound hl.bounds.1 hb.bound
  refine ⟨l*y.real+x.real*s,q*y.real+x.real*t+l*s,
    e*(y.real+s+t)+(x.real+l+q+e)*f+(l+q)*t+q*s,u*y.magnitude+x.magnitude*v,
    ?_,?_,?_,?_,?_⟩
  · rw [mulLinear]
    exact (hl.signed y.z y.y).add (hs.signedL x.z x.y)
  · rw [mulSecond]
    exact ((hq.signed y.z y.y).add (ht.signedL x.z x.y)).add (hl.prod hs)
  · have hz := ((hb.scale h2).add (hc.scaleL h1)).add (Envelope.linearProd hl hs)
    rw [← add_assoc _ (x.u*y.a)] at hz
    exact hz
  · exact (((he.scale h3).add (hf.scaleL h4)).add (hc.scaleL h5)).add
      (hb.scale hs.bounds.1)
  · rw [ha,hd,mulReal]
    ring

end Accurate

def Expr.value (v : ℕ → ℝ) : Expr → ℝ
  | .lit n => n
  | .input i => v i
  | .plus a b => a.value v + b.value v
  | .minus a b => a.value v - b.value v
  | .times a n => a.value v * n
  | .mul a b => a.value v * b.value v

theorem Expr.accurate {g : Point} {v : ℕ → Jet} {w : ℕ → ℝ}
    (h : ∀ i, Accurate g (v i) (w i)) (e : Expr) : Accurate g (e.apply v) (e.value w) := by
  induction e with
  | lit n => exact Accurate.lit _ _
  | input i => exact h i
  | plus _ _ ha hb => exact ha.plus hb
  | minus _ _ ha hb => exact ha.minus hb
  | times _ _ ha => exact ha.scale _
  | mul _ _ ha hb => exact ha.mul hb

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

def Packed.code (p : Packed) : ℤ := (p.u:ℤ)-p.v
def Models (g : Point) (p : Packed) (x : ℝ) := Rep g p.code x p.n
def IsLine (g : Point) (p : Packed) (x : ℝ) :=
  ∃ u z, Lin g p.code x p.n u z
def Positive (g : Point) (p : Packed) := ∃ x, Models g p x ∧ 0 ≤ x

variable {g : Point} {p q : Packed} {x y : ℝ}

theorem Packed.code_add (p q : Packed) : (p.plus q).code = p.code+q.code := by
  simp only [Packed.plus, code, plusN,Nat.cast_add]
  ring

theorem Packed.code_flip (p : Packed) : p.flip.code = -p.code := by
  simp only [flip,code]
  ring

theorem Packed.code_scale (p : Packed) (k : ℕ) : (p.scale k).code = p.code*k := by
  simp only [scale, code, timesN,Nat.cast_mul]
  ring

theorem Packed.code_mul (p q : Packed) : (p.mul q).code = p.code*q.code := by
  simp only [mul, code, timesN,plusN,Nat.cast_mul,Nat.cast_add]
  ring

namespace IsLine

theorem num (g : Point) (k : ℕ) : IsLine g (Packed.num k) k := by
  refine ⟨k,k,?_⟩
  simpa [Packed.num,Packed.code,addr_zero,Point.atIx_zero] using
    (Lin.atom (g := g) 0).scale k

theorem var (g : Point) (i : ℕ) (hi : i < 10) :
    IsLine g (Packed.var i) (g.t i) := by
  refine ⟨sid i*sid i,(g.t i)^2,?_⟩
  simpa [Packed.var,Packed.code] using Lin.variableAt g i hi

theorem add (h : IsLine g p x) (k : IsLine g q y) : IsLine g (p.plus q) (x+y) := by
  obtain ⟨u,a,hp⟩ := h
  obtain ⟨v,b,hq⟩ := k
  refine ⟨u+v,a+b,?_⟩
  rw [Packed.code_add]
  exact hp.add hq

theorem neg (h : IsLine g p x) : IsLine g p.flip (-x) := by
  obtain ⟨u,a,hp⟩ := h
  refine ⟨u,a,?_⟩
  rw [Packed.code_flip]
  exact hp.neg

theorem scale (h : IsLine g p x) (k : ℕ) : IsLine g (p.scale k) (x*k) := by
  obtain ⟨u,a,hp⟩ := h
  refine ⟨u*k,a*k,?_⟩
  rw [Packed.code_scale]
  exact hp.scale _

theorem models (h : IsLine g p x) : Models g p x := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.rep

theorem prod (h : IsLine g p x) (k : IsLine g q y) : Models g (p.mul q) (x*y) := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨_,_,hq⟩ := k
  unfold Models
  rw [Packed.code_mul]
  exact hp.prod hq

theorem sq (h : IsLine g p x) : Positive g (p.mul p) :=
  ⟨_,h.prod h,mul_self_nonneg x⟩

theorem bound (g : Point) (i : ℕ) (hi : i < 20) :
    ∃ a, IsLine g (Packed.bound i) a ∧ 0 ≤ a := by
  unfold Packed.bound
  split
  · rename_i h
    rw [Nat.ble_eq] at h
    have hh : i - 10 < 10 := by omega
    exact ⟨(↑(1:ℕ):ℝ)+g.t (i-10),(num g 1).add (var g _ hh),
      by push_cast; linarith [(abs_le.mp (g.ok _ hh)).1]⟩
  · rename_i h
    rw [Nat.ble_eq] at h
    have hh : i < 10 := by omega
    refine ⟨(↑(1:ℕ):ℝ)+ -g.t i,?_,by push_cast; linarith [(abs_le.mp (g.ok _ hh)).2]⟩
    have p := (num g 1).add (var g _ hh).neg
    simpa [Packed.num,Packed.var,Packed.plus,Packed.flip,plusN] using p

end IsLine

namespace Models

theorem add (h : Models g p x) (k : Models g q y) : Models g (p.plus q) (x+y) := by
  unfold Models
  rw [Packed.code_add]
  exact Rep.add h k

theorem scale (h : Models g p x) (k : ℕ) : Models g (p.scale k) (x*k) := by
  unfold Models
  rw [Packed.code_scale]
  exact Rep.scale h k

end Models

namespace Positive

theorem num (g : Point) (k : ℕ) : Positive g (Packed.num k) :=
  ⟨_,(IsLine.num g k).models, Nat.cast_nonneg k⟩

theorem add (h : Positive g p) (k : Positive g q) : Positive g (p.plus q) := by
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := k
  exact ⟨_,ha.add hb,add_nonneg ha' hb'⟩

theorem scale (h : Positive g p) (k : ℕ) : Positive g (p.scale k) := by
  obtain ⟨a,ha,ha'⟩ := h
  exact ⟨_,ha.scale k,mul_nonneg ha' (by positivity)⟩

theorem contradiction (h : Positive g p) {r k : ℕ} (hr : 0 < r) (hk : 128 ≤ k)
    (ht : (p.plus (Packed.num (Nat.mul k r))).check r = true) : False := by
  obtain ⟨a,ha,ha'⟩ := h
  have hz := ha.add (IsLine.num g (Nat.mul k r)).models
  apply Rep.impossible (p := p.plus (Packed.num (Nat.mul k r))) hz ht _ hr
  rw [timesN,Nat.cast_mul]
  have : (128:ℝ) ≤ k := by exact_mod_cast hk
  exact (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg r)).trans (le_add_of_nonneg_left ha')

end Positive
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

variable {g : Point} {x : Jet} {a : ℝ}

def Jet.center (x : Jet) := (x.z:ℤ)-x.y
def Jet.norm0 (x : Jet) := x.z+x.y
def Jet.degreeOne (x : Jet) := x.center+x.linear

theorem Jet.centerLinear (x : Jet) (g : Point) :
    Lin g x.center x.real x.norm0 x.norm0 (x.norm0:ℝ) := by
  have h := ((Lin.atom (g := g) 0).scale x.z).sub ((Lin.atom (g := g) 0).scale x.y)
  simpa [Jet.center,Jet.real,Jet.norm0,addr_zero,Point.atIx_zero] using h

theorem Jet.affine_code (x : Jet) :
    x.affine.code = x.degreeOne + ((x.b:ℤ)+x.r) := by
  simp only [Packed.code, Jet.degreeOne, Jet.center, Jet.linear, Jet.affine,plusN,Nat.cast_add]
  ring

theorem Accurate.affine (h : Accurate g x a) (ha : 0 ≤ a) : Positive g x.affine := by
  obtain ⟨l,q,e,w,hl,hq,hb,he,hz⟩ := h
  have H := ((x.centerLinear g).add hl).rep.add (Rep.lit g (x.b+x.r))
  refine ⟨x.real+l+((x.b+x.r:ℕ):ℝ),?_,?_⟩
  · unfold Models
    rw [Jet.affine_code, ← Nat.cast_add]
    have hn : x.affine.n = x.norm0 + x.a + (x.b+x.r) := by
      simp only [Jet.affine,Jet.norm0,plusN]
      omega
    rw [hn]
    exact H
  · rw [Nat.cast_add]
    linarith only [ha,hz,(abs_le.mp hb.bound).2,(abs_le.mp he.bound).2]

theorem Jet.quad_code (x : Jet) :
    x.quad.code = 2 * (x.degreeOne+x.second) + (x.w:ℤ) := by
  simp only [Packed.code, degreeOne, center, linear, second, quad,plusN,timesN,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem Accurate.quad (h : Accurate g x a) (ha : 0 ≤ a) : Positive g x.quad := by
  obtain ⟨l,q,e,w,hl,hq,hb,he,hz⟩ := h
  obtain ⟨r,hr,hr₁,_⟩ := he
  have H := ((((x.centerLinear g).add hl).rep.add hq).scaleL 2).add hr
  refine ⟨(↑(2:ℕ):ℝ)*(x.real+l+q)+r,?_,?_⟩
  · unfold Models
    rw [Jet.quad_code]
    have hn : x.quad.n = 2*(x.norm0+x.a+x.b)+2*x.r := by
      simp only [Jet.quad,Jet.norm0,plusN,timesN]
      omega
    rw [hn]
    exact H
  · push_cast
    linarith only [ha,hz,hr₁,le_abs_self e]

def twist (i : ℕ) (v : ℤ) := if Nat.beq (Nat.mod i 2) 0 then v else -v
def twisted (g : Point) (i : ℕ) :=
  if Nat.beq (Nat.mod i 2) 0 then g.t (Nat.div i 2) else -(g.t (Nat.div i 2))

theorem lin_twist (g : Point) (i : ℕ) (hi : i < 20) :
    ∃ u w, Lin g (twist i (sid (Nat.div i 2))) (twisted g i) 1 u w := by
  have h : Nat.div i 2 < 10 := by change i/2 < 10; omega
  have z := Lin.variableAt g _ h
  unfold twist twisted
  split
  · exact ⟨_,_,z⟩
  · exact ⟨_,_,z.neg⟩

theorem Jet.cross_code (x : Jet) (i : ℕ) :
    (x.cross i).code =
      2*(x.degreeOne+x.second+x.degreeOne*twist i (sid (Nat.div i 2))+x.w) + x.v := by
  unfold Packed.code cross twist
  dsimp only
  split <;> simp only [degreeOne,center,linear,second,plusN,timesN,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] <;> ring

theorem cross_nonneg {x q e r v s : ℝ} (ha : 0 ≤ x+q+e) (hs : |s| ≤ 1)
    (he : 2*|e| ≤ r) (hq : 2*|q| ≤ v) :
    0 ≤ 2*(x+q+x*s+r)+v := by
  have hm : 0 ≤ 1+s := by linarith [(abs_le.mp hs).1]
  have hh : e*(1+s) ≤ 2*|e| := by
    calc
      _ ≤ |e| *(1+s) := mul_le_mul_of_nonneg_right (le_abs_self _) hm
      _ ≤ |e| *2 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hs).2]) (abs_nonneg _)
      _ = _ := mul_comm .. 
  have hh' : q*s ≤ |q| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs)
  linarith only [hh,hh',he,hq,mul_nonneg ha hm]

theorem Accurate.cross (h : Accurate g x a) (ha : 0 ≤ a) (i : ℕ) (hi : i < 20) :
    Positive g (x.cross i) := by
  obtain ⟨l,q,e,w,hl,hq,hb,he,hz⟩ := h
  obtain ⟨r,hr,hr₁,_⟩ := he
  obtain ⟨v,hv,hv₁,_⟩ := hb
  obtain ⟨u,z,hs⟩ := lin_twist g i hi
  have hl' := (x.centerLinear g).add hl
  have H := ((((hl'.rep.add hq).add (hl'.prod hs)).add hr).scaleL 2).add hv
  refine ⟨(↑(2:ℕ):ℝ)*(x.real+l+q+(x.real+l)*twisted g i+r)+v,?_,?_⟩
  · unfold Models
    rw [Jet.cross_code]
    have hn : (x.cross i).n =
        2*(x.norm0+x.a+x.b+(x.norm0+x.a)*1+2*x.r)+2*x.b := by
      simp only [Jet.cross,Jet.norm0,plusN,timesN]
      omega
    rw [hn]
    exact H
  · push_cast
    refine cross_nonneg (by rw [← hz]; exact ha) ?_ hr₁ hv₁
    simpa only [Nat.cast_one] using hs.bounds.1

end


end BDH
