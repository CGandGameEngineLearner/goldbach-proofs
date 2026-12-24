import Conjectures.ArxivProblems.BalancedDenseHalf.Block
import Conjectures.ArxivProblems.BalancedDenseHalf.State

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace Large

def delta : ℝ := 4*target-1/4

theorem deltaPos : 0 < delta := by norm_num [delta,target]

theorem testQuad_sound {m n : ℚ} (h : testQuad m n = true) (t : ℝ) (ht : t ≤ 1/2) :
    0 ≤ (m:ℝ)+n*t+delta*t^2 := by
  have hd := deltaPos
  have hp : (floorCost : ℝ) = delta := by norm_num [floorCost,tgt,delta,target]
  unfold testQuad at h
  split at h
  · rename_i ha
    rw [decide_eq_true_eq] at h
    have h1 : (n:ℝ) ≤ -(floorCost:ℝ) := by exact_mod_cast ha
    have h2 : 0 ≤ 4*(m:ℝ)+2*(n:ℝ)+(floorCost:ℝ) := by exact_mod_cast h
    rw [hp] at h1 h2
    have h3 := mul_nonneg (show 0 ≤ -(n:ℝ)-delta by linarith) (sub_nonneg.mpr ht)
    linarith [mul_nonneg hd.le (sq_nonneg (t-1/2))]
  · rw [decide_eq_true_eq] at h
    have h2 : (n:ℝ)^2 ≤ 4*(floorCost:ℝ)*m := by exact_mod_cast h
    rw [hp] at h2
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*delta by positivity)
    linarith [sq_nonneg (2*delta*t+n)]

namespace Recipe

variable (r : Recipe)
def α : ℝ := r.weight
def θ : ℝ := r.slope
def z (h : ℝ) : ℝ := if r.full then h else r.size
def cheap (p x y u g : ℝ) :=
  let a := r.z (1-p-x)
  let b := r.z (1-p-y)
  target-((a+b)/4-a*b)*u-a*b*g
def inc (p x y u g : ℝ) :=
  let h := 1-p-x
  let j := 1-p-y
  let a := r.z h
  let b := r.z j
  (a*b-(1/2-p)*(a+b)/2)*u+(h*j-a*b)*g
def emin (p x y u g : ℝ) := target-(x+y)/4+x*y+r.inc p x y u g

def factor (r : Recipe) (b e c xy : ℝ) :=
  if r.slope < 0 then 22/23*c else if r.slope = 0 then b+22/23*e-156/575*xy
  else b+(16*r.θ-2)*e-8*r.θ^2*xy

def value (p x y u g : ℝ) := r.factor (4*target-(x+y)/2+x*y)
  (r.emin p x y u g) (r.inc p x y u g) (x*y)

def cond (p x y u g t : ℝ) :=
  let h := 1-p-x
  let j := 1-p-y
  let H := g*h*j
  let q := (1-r.α)*u
  let A := r.value p x y u g-(2*r.α-1)*H
  let D := (q^2/4+r.α*q)*h*j+r.α^2*H
  if r.impossible then r.emin p x y u g-x*y/4
  else A-D+(q*(h+j)/4-2*A)*t+delta*t^2

def Good (p x y u g : ℝ) : Prop := 0 ≤ r.cheap p x y u g ∧
  ∀ t : ℝ, t ≤ 1/2 → 0 ≤ r.cond p x y u g t

theorem vertex_sound {p x y u g : ℚ} (h : r.vertex p x y u g = true) :
    r.Good p x y u g := by
  unfold vertex at h
  dsimp only at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : (tgt : ℝ) = target := by norm_num [tgt,target]
  constructor
  · have hh : 0 ≤ (((tgt-((r.portion (1-p-x)+r.portion (1-p-y))/4-
        r.portion (1-p-x)*r.portion (1-p-y))*u-r.portion (1-p-x)*r.portion (1-p-y)*g : ℚ)):ℝ) :=
      Rat.cast_nonneg.mpr h.1
    simpa only [cheap,z,portion,apply_ite Rat.cast, Rat.cast_sub, Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,hp] using hh
  intro t ht
  have hh := h.2
  unfold cond
  dsimp only
  split
  · rename_i h0
    rw [if_pos h0,decide_eq_true_eq] at hh
    apply sub_nonneg.mpr
    have hh' := (Rat.cast_le (K := ℝ)).mpr hh
    simpa only [emin,inc,z,portion, apply_ite Rat.cast, Rat.cast_sub, Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,hp] using hh'
  · rename_i h0
    rw [if_neg h0] at hh
    have hh' := testQuad_sound hh t ht
    simp only [value,factor,emin,inc,α,θ,z,portion,apply_ite Rat.cast, Rat.cast_sub, Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,hp] at hh' ⊢
    convert hh' using 1 <;> ring
end Recipe
end Large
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
namespace Large
theorem between {a b x f l r : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hab : a < b)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (h : (b-x)*l+(x-a)*r ≤ (b-a)*f) : 0 ≤ f :=
  nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg (sub_nonneg.mpr hb) hl)
    (mul_nonneg (sub_nonneg.mpr ha) hr)).trans h) (sub_pos.mpr hab)

namespace Recipe
variable (r : Recipe)
def slopeZ : ℝ := if r.full then 1 else 0
def constZ : ℝ := if r.full then 0 else r.size
theorem z_eq (h : ℝ) : r.z h = r.slopeZ*h+r.constZ := by
  unfold z slopeZ constZ
  split <;> ring

def kb : ℝ := if r.slope < 0 then 0 else 1
def ke : ℝ := if r.slope < 0 then 0 else if r.slope = 0 then 22/23 else 16*r.θ-2
def kc : ℝ := if r.slope < 0 then 22/23 else 0
def kn : ℝ := if r.slope < 0 then 0 else if r.slope = 0 then 156/575 else 8*r.θ^2

theorem factor_eq (b e c xy : ℝ) :
    r.factor b e c xy = r.kb*b+r.ke*e+r.kc*c-r.kn*xy := by
  unfold factor kb ke kc kn
  split_ifs <;> ring

set_option maxHeartbeats 1400000 in
theorem mixX {p a b x y u g : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hl : r.Good p a y u g) (hr : r.Good p b y u g) :
    r.Good p x y u g := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · rw [show x = a by linarith]; exact hl
  constructor
  · apply between ha hb h hl.1 hr.1
    simp only [cheap,z_eq]
    exact le_of_eq (by ring)
  intro t ht
  apply between ha hb h (hl.2 t ht) (hr.2 t ht)
  simp only [cond,value,factor_eq,emin,inc,z_eq]
  split <;> exact le_of_eq (by ring)

theorem swap (p x y u g : ℝ) (h : r.Good p x y u g) : r.Good p y x u g := by
  have he : r.cheap p y x u g = r.cheap p x y u g := by unfold cheap; ring
  constructor
  · rw [he]; exact h.1
  intro t ht
  have ht' : r.cond p y x u g t = r.cond p x y u g t := by
    have hi : r.inc p y x u g = r.inc p x y u g := by unfold inc; ring
    simp only [cond,value,emin,hi,add_comm y x,mul_comm y x]
    split <;> ring
  rw [ht']
  exact h.2 t ht

end Recipe
end Large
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
namespace Large.Recipe
variable (r : Recipe)
set_option maxHeartbeats 900000 in
theorem mixU {p x u a b g : ℝ}
    (ha : a ≤ u) (hb : u ≤ b) (hl : r.Good p x x a g) (hr : r.Good p x x b g) :
    r.Good p x x u g := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · rw [show u = a by linarith]; exact hl
  constructor
  · apply between ha hb h hl.1 hr.1
    simp only [cheap]
    exact le_of_eq (by ring)
  intro t ht
  apply between ha hb h (hl.2 t ht) (hr.2 t ht)
  simp only [cond,value,factor_eq,emin,inc]
  split
  · exact le_of_eq (by ring)
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr ha))
    (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg ((1-r.α)*(1-p-x)/2)))
  apply sub_nonneg.mp
  convert he using 1
  ring

set_option maxHeartbeats 900000 in
theorem mixG {p x u g a b : ℝ}
    (ha : a ≤ g) (hb : g ≤ b) (hl : r.Good p x x u a) (hr : r.Good p x x u b) :
    r.Good p x x u g := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · rw [show g = a by linarith]; exact hl
  constructor
  · apply between ha hb h hl.1 hr.1
    simp only [cheap]
    exact le_of_eq (by ring)
  intro t ht
  apply between ha hb h (hl.2 t ht) (hr.2 t ht)
  simp only [cond,value,factor_eq,emin,inc]
  split <;> exact le_of_eq (by ring)

theorem diag {p x u g a b : ℝ}
    (ha : a ≤ x) (hb : x ≤ b)
    (hl : r.Good p a a u g) (hm : r.Good p b a u g)
    (hn : r.Good p a b u g) (hr : r.Good p b b u g) : r.Good p x x u g :=
  r.mixX ha hb (r.swap _ _ _ _ _ (r.mixX ha hb hl hm))
    (r.swap _ _ _ _ _ (r.mixX ha hb hn hr))

end Large.Recipe
end

end BDH
