import Conjectures.ArxivProblems.BalancedDenseHalf.Upper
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

abbrev Vec := ℕ → ℝ

def feed (x : Vec) (t i : ℕ) : ℝ :=
  if Nat.blt i 10 then 1000000*x i
  else if Nat.beq i 10 then (part t 0 15 : ℝ) - 10000
  else if Nat.beq i 11 then (part t 15 15 : ℝ) - 10000
  else (Nat.shiftRight t 30 : ℝ)

def Allowed (mask : ℕ) (x : Vec) : Prop :=
  ∀ i : ℕ, part mask i 1 = 1 → ∀ t : ℕ, 0 ≤ (formula i).value (feed x t)

def Cell.Holds (b : Cell) (x : Vec) : Prop :=
  ∀ i < 10, 2 * (b.low i:ℝ) ≤ 1000000*x i ∧ 1000000*x i ≤ 2*(b.high i:ℝ)

def Tracks (g : Point) (b : Cell) (x : Vec) : Prop :=
  ∀ i < 10, (b.mid i:ℝ)+(b.rad i:ℝ)*g.t i = 1000000*x i

variable {mask : ℕ} {x : Vec} {b : Cell} {g : Point}

theorem Cell.Holds.tracks (h : b.Holds x) : ∃ g, Tracks g b x := by
  let u := fun i => (1000000*x i-(b.mid i:ℝ))/(b.rad i:ℝ)
  have hx (i : ℕ) (hi : i < 10) : |1000000*x i-(b.mid i:ℝ)| ≤ (b.rad i:ℝ) := by
    obtain ⟨hl,hu⟩ := h i hi
    have hle : b.low i ≤ b.high i := by
      have hl' : (b.low i:ℝ) ≤ (b.high i:ℝ) := by linarith
      exact_mod_cast hl'
    change |1000000*x i-((b.low i+b.high i:ℕ):ℝ)| ≤ ((b.high i-b.low i:ℕ):ℝ)
    rw [Nat.cast_sub hle,Nat.cast_add]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hu : ∀ i < 10, |u i| ≤ 1 := by
    intro i hi
    unfold u
    by_cases hz : b.rad i = 0
    · simp [hz]
    rw [abs_div,Nat.abs_cast,div_le_iff₀ (by positivity : 0 < (b.rad i:ℝ)),one_mul]
    exact hx _ hi
  refine ⟨⟨u,hu⟩,?_⟩
  intro i hi
  change (b.mid i:ℝ)+(b.rad i:ℝ)*u i = _
  unfold u
  by_cases hz : b.rad i = 0
  · have ht := hx i hi
    rw [hz,Nat.cast_zero,abs_nonpos_iff,sub_eq_zero] at ht
    rw [hz,Nat.cast_zero,zero_mul,add_zero,ht]
  rw [mul_div_cancel₀ _ (by exact_mod_cast hz : (b.rad i:ℝ) ≠ 0)]
  ring

theorem Tracks.input (h : Tracks g b x) (t i : ℕ) :
    Accurate g (b.input t i) (feed x t i) := by
  unfold Cell.input feed
  split
  · rename_i hi
    rw [Nat.blt_eq] at hi
    rw [← h i hi]
    exact Accurate.box _ _ _ _ hi
  split
  · simpa only [Nat.cast_ofNat] using
      (Accurate.lit g (part t 0 15)).minus (Accurate.lit g 10000)
  split
  · simpa only [Nat.cast_ofNat] using
      (Accurate.lit g (part t 15 15)).minus (Accurate.lit g 10000)
  exact Accurate.lit g _

theorem Tracks.row (h : Tracks g b x) (ok : Allowed mask x) (i t k : ℕ) :
    Positive g (rowTerm mask b i t k) := by
  unfold rowTerm
  split
  · rename_i hu
    rw [Nat.ble_eq] at hu
    split
    · rename_i he
      rw [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at he
      obtain ⟨y,hy,hyp⟩ := IsLine.bound g (i-128) (by omega)
      dsimp only
      split
      · exact ⟨_,hy.models,hyp⟩
      · obtain ⟨z,hz,hzp⟩ := IsLine.bound g (k-2) (by omega)
        exact ⟨_,hy.prod hz,mul_nonneg hyp hzp⟩
    · exact Positive.num _ _
  split
  · rename_i hm
    rw [Nat.beq_eq] at hm
    have hp := (formula i).accurate (h.input t)
    have hq := ok i hm t
    dsimp only
    split
    · exact hp.affine hq
    split
    · exact hp.quad hq
    split
    · rename_i hk
      rw [Nat.ble_eq] at hk
      exact hp.cross hq (k-2) (by omega)
    exact Positive.num _ _
  exact Positive.num _ _

theorem Tracks.weights (h : Tracks g b x) (ok : Allowed mask x) (bits d w : ℕ) :
    Positive g (BDH.weights mask b bits d w) := by
  induction d generalizing w with
  | zero => exact Positive.num _ _
  | succ d ih =>
    rw [BDH.weights]
    split
    · exact Positive.num _ _
    · exact ((h.row ok _ _ _).scale _).add (ih _)

theorem entryLine (g : Point) (bits v j : ℕ) : ∃ a, IsLine g (lineEntry bits v j) a := by
  unfold lineEntry
  let c := Nat.div (Nat.mod v (Nat.shiftLeft 1 bits)) 2
  have he : ∃ a, IsLine g (if Nat.beq j 0 then Packed.num c
      else if Nat.ble j 10 then (Packed.var (Nat.sub j 1)).scale c else Packed.num 0) a := by
    split
    · exact ⟨_,IsLine.num g c⟩
    split
    · rename_i h
      rw [Nat.ble_eq] at h
      exact ⟨_,(IsLine.var g (j-1) (by omega)).scale c⟩
    exact ⟨_,IsLine.num g 0⟩
  obtain ⟨a,ha⟩ := he
  dsimp only
  split
  · exact ⟨_,ha⟩
  exact ⟨_,ha.neg⟩

theorem isLine (g : Point) (bits d v j : ℕ) : ∃ a, IsLine g (line bits d v j) a := by
  induction d generalizing v j with
  | zero => exact ⟨_, IsLine.num g _⟩
  | succ d ih =>
    obtain ⟨x,hx⟩ := entryLine g bits v j
    obtain ⟨y,hy⟩ := ih (Nat.shiftRight v bits) (Nat.add j 1)
    exact ⟨_,hx.add hy⟩

theorem nonnegSquares (g : Point) (bits d v : ℕ) : Positive g (squares bits d v) := by
  induction d generalizing v with
  | zero => exact Positive.num g _
  | succ d ih =>
    obtain ⟨x,hx⟩ := isLine g bits (d+1) v (Nat.sub 10 d)
    exact hx.sq.add (ih _)

theorem posShift (k : ℕ) : 0 < Nat.shiftLeft 1 k := by
  change 0 < 1 <<< k
  rw [Nat.shiftLeft_eq]
  positivity

theorem psdSound {v : ℕ} (h : b.Holds x) (ok : Allowed mask x)
    (ht : psdCheck mask b v = true) : False := by
  obtain ⟨g,hg⟩ := h.tracks
  let z := Nat.shiftRight v 30
  let d := part v 18 6
  have hw := hg.weights ok (part v 24 6) 120 (Nat.shiftRight z (Nat.mul 66 d))
  have he := (nonnegSquares g d 11 z).scale (Nat.shiftLeft 1 (Nat.mul 2 (part v 9 9)))
  exact (hw.add he).contradiction (posShift (part v 0 9)) (k := 128) le_rfl ht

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

def Reached (x : Vec) (j m : ℕ) : Prop :=
  if Nat.beq (Nat.mod j 2) 0 then (m:ℝ) ≤ 1000000*x (j/2)
  else 1000000*x (j/2) ≤ (m:ℝ)

variable {g : Point} {x : Vec} {b c : Cell} {j v n mask : ℕ}

theorem Tracks.target (h : Tracks g b x) {w : Packed} (hw : Positive g w)
    (m : ℕ) (hneg : ¬(j < 20 ∧ Reached x j m)) : Positive g (cutTarget b j m w) := by
  unfold cutTarget
  split
  · rename_i hi
    rw [Nat.blt_eq] at hi
    let i := Nat.div j 2
    have hj : i < 10 := by change j/2 < 10; omega
    have hd := h _ hj
    have ht := (IsLine.num g m).add
      ((IsLine.num g (b.mid i)).add ((IsLine.var g i hj).scale (b.rad i))).neg
    have hs : ¬Reached x j m := fun H => hneg ⟨hi,H⟩
    rw [mul_comm (b.rad i:ℝ)] at hd
    dsimp only
    apply Positive.add (hw.scale _)
    apply Positive.scale
    unfold Reached at hs
    split
    · rename_i hk
      rw [ite_eq_left hk] at hs
      refine ⟨_,ht.models,?_⟩
      rw [hd]
      change ¬(m:ℝ) ≤ 1000000*x i at hs
      linarith
    · rename_i hk
      rw [ite_eq_right hk] at hs
      refine ⟨_,ht.neg.models,?_⟩
      rw [hd]
      change ¬1000000*x i ≤ (m:ℝ) at hs
      linarith
  exact hw

theorem cut_sound (h : b.Holds x) (ok : Allowed mask x) (ht : cutCheck mask b v = true) :
    part v 0 5 < 20 ∧ Reached x (part v 0 5) (2*part v 6 19) := by
  obtain ⟨g,hg⟩ := h.tracks
  simp only [cutCheck, Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ht
  obtain ⟨⟨hk,hm⟩,hq⟩ := ht
  have H : part v 5 20 = 2 * part v 6 19 := by
    change part v 5 20 % 2 = 0 at hm
    change v >>> 5 % (1 <<< 20) = 2 * (v >>> 6 % (1 <<< 19))
    change v >>> 5 % (1 <<< 20) % 2 = 0 at hm
    norm_num [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] at hm ⊢
    omega
  rw [← H]
  by_contra hn
  have hw := hg.weights ok (part v 43 6) 120 (Nat.shiftRight v 49)
  exact (hg.target hw _ hn).contradiction (posShift (part v 34 9)) hk hq

theorem Cell.Holds.set (h : b.Holds x) (hs : Reached x j (2*n)) : (b.set j n).Holds x := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := h i hi
  simp only [Cell.set,Reached,Nat.cast_mul,Nat.cast_ofNat] at hs ⊢
  split
  · rename_i hk
    rw [ite_eq_left hk] at hs
    refine ⟨?_,h₂⟩
    dsimp only
    split
    · rename_i hh
      rw [Nat.beq_eq] at hh
      rw [hh]
      exact hs
    · exact h₁
  · rename_i hk
    rw [ite_eq_right hk] at hs
    refine ⟨h₁,?_⟩
    dsimp only
    split
    · rename_i hh
      rw [Nat.beq_eq] at hh
      rw [hh]
      exact hs
    · exact h₂

theorem clipSound (h : b.Holds x) (ok : Allowed mask x) {l : List ℕ}
    (hl : l.all (cutCheck mask b) = true) (hc : c.Holds x) : (c.applyCuts l).Holds x := by
  induction l generalizing c with
  | nil => exact hc
  | cons v l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hl
    have H := cut_sound h ok hl.1
    apply ih hl.2
    unfold Cell.shrink
    simp only [Nat.blt_eq, ite_eq_left H.1]
    exact hc.set H.2

theorem Cell.Holds.fork (h : b.Holds x) (i a : ℕ) :
    (b.left i a).Holds x ∨ (b.right i a).Holds x := by
  rcases le_total (1000000*x i) (2*(a:ℝ)) with hl|hr
  · left
    apply h.set
    unfold Reached
    rw [plusN,timesN]
    have h1 : Nat.beq (Nat.mod (2*i+1) 2) 0 = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq,Nat.beq_eq]
      change (2*i+1) % 2 ≠ 0
      omega
    rw [h1,ite_eq_right (by decide : ¬false=true),show (2*i+1)/2=i by omega]
    push_cast
    exact hl
  · right
    apply h.set
    unfold Reached
    rw [timesN]
    have h1 : Nat.beq (Nat.mod (2*i) 2) 0 = true := by
      rw [Nat.beq_eq]
      change (2*i) % 2 = 0
      omega
    rw [ite_eq_left h1,show (2*i)/2=i by omega]
    push_cast
    exact hr

theorem Cell.Holds.transfer (h : b.Holds x) (he : b.agrees c = true) : c.Holds x := by
  intro i hi
  have e := List.all_eq_true.mp he i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,Nat.beq_eq] at e
  rw [← e.1,← e.2]
  exact h _ hi

theorem Cell.Holds.live (h : b.Holds x) (he : b.dead = true) : False := by
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp he
  rw [Nat.blt_eq] at he
  obtain ⟨hl,hu⟩ := h i (List.mem_range.mp hi)
  have : (b.high i:ℝ) < (b.low i:ℝ) := by exact_mod_cast he
  linarith

end



theorem Tree.sound {x : Vec} {mask : ℕ} (ok : Allowed mask x) {b : Cell}
    (t : Tree) (h : b.Holds x) (ht : t.check mask b = true) : False := by
  induction t generalizing b with
  | leaf v =>
    rw [Tree.check] at ht
    split at ht
    · exact h.live ht
    · exact psdSound h ok ht
  | clip l t ih =>
    rw [Tree.check, Bool.and_eq_true] at ht
    exact ih (clipSound h ok ht.1 h) ht.2
  | split i a t u ih it =>
    rw [Tree.check, Bool.and_eq_true, Bool.and_eq_true] at ht
    exact (h.fork i a).elim (fun hb => ih hb ht.1.2) (fun hb => it hb ht.2)

theorem linkSound {x : Vec} {mask : ℕ} (ok : Allowed mask x) {b c : Cell}
    (l : List (List ℕ)) (h : b.Holds x) (ht : linkChecks mask c l b = true) :
    c.Holds x := by
  induction l generalizing b with
  | nil => exact h.transfer ht
  | cons a l ih =>
    rw [linkChecks, Bool.and_eq_true] at ht
    exact ih (clipSound h ok ht.1 h) ht.2

theorem Refuted.sound {x : Vec} {b : Cell} {mask : ℕ} (r : Refuted mask b)
    (ok : Allowed mask x) (h : b.Holds x) : False := by
  induction r with
  | ofTree t ht => exact t.sound ok h ht
  | ofClip cuts _ ht ih => exact ih (linkSound ok cuts h ht)
  | ofSplit i a _ _ ht ih it =>
    rw [Bool.and_eq_true,Bool.and_eq_true] at ht
    rcases h.fork i a with hl|hr
    · exact ih (hl.transfer ht.1.2)
    · exact it (hr.transfer ht.2)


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

def target : ℝ := 425/6498
def cap : ℝ := 77/200
def beta : ℝ := 1/30

structure State where
  s : ℝ
  p : ℝ
  f : ℝ
  t : ℝ
  e : ℝ
  H : ℝ
  xi : ℝ
  S : ℝ
  m : ℝ
  J : ℝ

namespace State
variable (z : State)

def vec : Vec
  | 0 => z.s
  | 1 => z.p
  | 2 => z.f
  | 3 => z.t
  | 4 => z.e
  | 5 => z.H
  | 6 => z.xi
  | 7 => z.S
  | 8 => z.m
  | _ => z.J

def d := 1/2+z.s
def c := 1/2-z.s
def r := z.d-z.p
def U := 2*z.s
def D := z.U+1/5
def K := z.H+z.s*z.c-target
def M := 2*z.H+z.xi
def N := z.M-z.m
def B := 2*z.e-z.S
def X := z.e-z.S
def F := z.S+beta*z.p
def W := z.d*z.F-2*beta*z.e
def Z := (6/5*z.D+z.c^2)*z.xi
def E := z.d*z.c+z.e-z.H-z.xi
def y := z.c*z.t
def a := 1/2-z.y
def gap := z.c-z.y
def A := z.d-cap
def lead := (z.e-z.H-target)*z.A^2*z.D+z.M*(z.A/2-3*z.M/4)*z.D+z.xi*z.M*z.A
def sf := (z.s*z.A+z.M)*z.A*z.D

def tangent (x h u : ℝ) := u^2*h-2*u*x
def score (v u w : ℝ) := (z.p+v^2*z.r)*z.F-beta*(z.S+v^2*z.B) +
  tangent (v*z.S) z.p u + tangent (z.S+2*v*z.X) z.r w

def tailTerm (u w : ℝ) := tangent z.m z.p u + tangent z.N z.r w

def moment (k q u w : ℝ) :=
  z.Z+z.D*((k-z.U)*z.m+(q-z.U)*z.N+z.tailTerm u w)

def lambda (q u w : ℝ) :=
  z.D*(z.K*(2*z.e+z.J)+2*z.s^2*q*z.J) +
    z.s*(z.Z-z.D*z.U*z.M+z.D*z.tailTerm u w)

def shortLambda (u w : ℝ) :=
  z.D*(z.c*z.K*(2*z.e+z.J)+z.s*(z.s*z.c-z.H)*z.J/2) +
    z.s*z.c*(z.Z-z.D*z.U*z.M+z.D*z.tailTerm u w)

def outside (b w x : ℝ) :=
  (x+(1/2-b)*b-target)*z.c^2+z.H*(1/2-b)^2-z.c*(1/2-b)*w

def onLeft (x w : ℝ) :=
  z.a*z.y-target+z.f^2*x+z.t^2*z.H-w*z.f*z.t

def onRight (x w l : ℝ) :=
  z.e-z.H+z.gap*(1/2-z.gap)-target+z.H*z.t^2-z.xi*(1-z.t)-z.f*l+
    z.f^2*x+z.f*(1-z.t)*w

def balance (l w : ℝ) := z.e-z.H+z.s*(z.c-2*z.y)-z.xi*(1-z.t)-z.f*(l-w)

def tilted (u v w : ℝ) :=
  (z.W*z.p-2*u*z.S*z.p+u^2*z.p^2-2*w*z.B*z.p+v^2*z.S+w^2*(z.r*z.p-z.S))*
     (z.sf*z.s) + 2*(w-v)*z.S*(z.lead*z.s+z.sf*z.K)

def slack (i : ℕ) (u v w : ℝ) : ℝ :=
  match i with
  | 0 => z.E-4*target
  | 1 => z.d^2/4-z.e
  | 2 => z.c^2/3-z.H
  | 3 => z.d*z.c-z.M
  | 4 => z.c*z.D-z.xi
  | 5 => (z.d*z.U-2*z.e+z.M)*z.D+z.d*z.xi
  | 6 => (z.d-2*z.E)*z.D+z.xi
  | 7 => z.d*z.s-2*z.e
  | 8 => z.K+z.s^2/4
  | 9 => z.X
  | 10 => z.N
  | 11 => z.r^2/4-z.X
  | 12 => z.s*z.p-z.S
  | 13 => z.r*z.p-z.S
  | 14 => z.s*z.r-z.B
  | 15 => (z.m+z.U*z.p-z.S)*z.D+z.p*z.xi
  | 16 => (z.N+z.U*z.r-z.B)*z.D+z.r*z.xi
  | 17 => z.c*z.p-z.m
  | 18 => z.c*z.r-z.N
  | 19 => -z.K
  | 20 => z.K*z.r^2+z.s^2*z.X-z.s*z.r*z.N
  | 21 => z.s-z.p
  | 22 => (z.K-z.m)*z.r^2+(z.s-z.p)*z.r*(z.S-z.N)+(z.s-z.p)^2*z.X
  | 23 => z.r-z.a
  | 24 => (z.U*z.r-z.B+z.N)*z.c-z.xi*z.r
  | 25 => z.onLeft z.X z.N
  | 26 => z.onRight z.X z.N z.B
  | 27 => z.J+2*z.e-z.d*z.s
  | 28 => z.f*z.r-z.a
  | 29 => z.balance z.B z.N
  | 30 => -(z.J+2*z.e-z.d*z.s)
  | 31 => -(z.f*z.r-z.a)
  | 32 => -z.balance z.B z.N
  | 33 => z.score 1 u v
  | 34 => z.score (1/2) u v
  | 35 => z.score (3/2) u v
  | 36 => z.score 2 u v
  | 37 => (z.p+4*z.r)*z.F-beta*(z.S+4*z.B)+9/4*z.r*z.X+
      tangent (2*z.S) z.p u+tangent (z.S+5*z.X) z.r v
  | 38 => z.W+tangent (2*z.e) z.d u
  | 39 => z.moment z.s z.s u v
  | 40 => z.moment z.r z.s u v
  | 41 => z.Z+z.D*(-z.U*z.M+z.W/4+tangent (z.m-z.S/2) z.p u+
      tangent (z.N-z.B/2) z.r v)
  | 42 => z.lambda z.s u v
  | 43 => z.d*cap-2*z.e
  | 44 => cap*z.p-z.S
  | 45 => cap*z.r-z.B
  | 46 => z.K
  | 47 => z.d*z.s-z.J
  | 48 => cap*(z.d*z.s-z.J)-2*z.s*z.e
  | 49 => 2*z.X-(z.s-z.p)*cap
  | 50 => (z.K-z.m+(z.s-z.p)*(z.p+z.s)/4)*z.c-(z.s-z.p)*z.H/2
  | 51 => z.moment cap cap u v
  | 52 => z.moment z.r cap u v
  | 53 => z.W+z.d*z.s^2-4*z.s*z.e+tangent (2*z.e+2*z.J-z.d*z.s) z.d u
  | 54 => z.lambda cap u v
  | 55 => (z.s-z.p)*cap-2*z.X
  | 56 => z.p-z.s
  | 57 => z.K*z.p-z.s*z.m
  | 58 => z.outside z.p z.m 0
  | 59 => (44/100-z.c)*z.p-z.S+z.m
  | 60 => (43/100-z.c)*z.p-z.S+z.m
  | 61 => z.outside z.r z.N z.X
  | 62 => z.p-z.a
  | 63 => (z.U*z.p-z.S+z.m)*z.c-z.xi*z.p
  | 64 => z.onLeft 0 z.m
  | 65 => z.onRight 0 z.m z.S
  | 66 => z.f*z.p-z.a
  | 67 => z.balance z.S z.m
  | 68 => -(z.f*z.p-z.a)
  | 69 => -z.balance z.S z.m
  | 70 => z.e-z.s*cap
  | 71 => z.s*z.c-z.H
  | 72 => z.shortLambda u v
  | 73 => -(z.e-z.s*cap)
  | 74 => (z.S-z.s*z.p)*z.A-z.M*z.p
  | 75 => z.tilted u v (v+w)
  | 76 => -((z.S-z.s*z.p)*z.A-z.M*z.p)
  | 77 => (z.p-z.s)*z.A-z.M
  | 78 => z.p*z.lead-(z.S-z.m)*z.sf
  | 79 => -((z.p-z.s)*z.A-z.M)
  | _ => 0

def Pass (i : ℕ) : Prop := ∀ u v w : ℝ, 0 ≤ w → 0 ≤ z.slack i u v w
def Meets (mask : ℕ) : Prop := ∀ i : ℕ, mask.testBit i = true → z.Pass i

end State
end


end BDH
