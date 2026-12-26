import Conjectures.Oeis.A256544Problem.Floor
import Conjectures.Oeis.A256544Problem.Local

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Local

structure Pitch (m d : ℕ) : Prop where
  pos : 0 < m
  size : d=4*m ∨ d=2*m ∧ m % 2=1

structure Case (m n : ℕ) (L : ℤ) (s b r : ℕ) : Prop where
  pos : 0 < m
  odd : L % 8=3
  total : (s:ℤ)^2*L=8*((n:ℤ)*m+b)+3
  norm : L % (8*m)=8*(r:ℤ)+3
  scale : s=1 ∨ s=3 ∨ s=5
  no : ¬Rep m n

structure Fits (d : ℕ) (v : V) (x y z : ℕ) : Prop where
  hx : v.x ≡ x [ZMOD d]
  hy : v.y ≡ y [ZMOD d]
  hz : v.z ≡ z [ZMOD d]

structure Mark (d : ℕ) (v : V) (x y z : ℕ) : Prop extends Fits d v x y z where
  bx : 0 < x ∧ x < d
  by' : 0 < y ∧ y < d
  bz : 0 < z ∧ z < d

variable {m n d s b r x y z : ℕ} {L : ℤ} {v : V}

theorem Pitch.bound (h : Pitch m d) : 0 < d ∧ d ≤ 4*m := by
  have := h.pos
  rcases h.size with h₁|⟨h₁,_⟩ <;> omega

theorem Pitch.four (h : Pitch m d) : (d:ℤ) ∣ 4*(m:ℤ) := by
  rcases h.size with rfl | ⟨rfl,_⟩
  · simp
  exact ⟨2,by push_cast;ring⟩
theorem Pitch.two (h : Pitch m d) : (2:ℤ) ∣ d := by
  rcases h.size with h₁|⟨h₁,_⟩ <;> omega

theorem Pitch.odd (h : Pitch m d) {a : ℤ} (ha : a % 2=1)
    (he : a ≡ x [ZMOD d]) : x % 2=1 := by
  have hh := (he.of_dvd h.two)
  unfold Int.ModEq at hh
  omega

theorem Pitch.square (h : Pitch m d) {a : ℤ} (ha : a % 2=1)
    (e : a ≡ x [ZMOD d]) : a^2 ≡ (x:ℤ)^2 [ZMOD 8*m] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp e
  rw [Int.modEq_iff_dvd,show (x:ℤ)=a+d*u by omega]
  rcases h.size with rfl | ⟨rfl,hm⟩
  · exact ⟨a*u+2*m*u^2,by push_cast;ring⟩
  have hv : (2:ℤ) ∣ u*(a+m*u) := by
    have hma : (m:ℤ) % 2=1 := by omega
    rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod,Int.add_emod,Int.mul_emod (m:ℤ),ha,hma]
    have := Int.emod_nonneg u (by decide : (2:ℤ)≠0)
    have := Int.emod_lt_of_pos u (by decide : (0:ℤ)<2)
    interval_cases u % 2 <;> norm_num
  obtain ⟨c,hc⟩ := hv
  refine ⟨c,?_⟩
  push_cast
  linear_combination 4*(m:ℤ)*hc

theorem rt_lt (hm : 0 < m) (x : ℕ) : rt m x < m := Nat.mod_lt _ hm

theorem rt_sq (hm : 0 < m) (hx : x % 2=1) :
    (x:ℤ)^2 % (8*m)=8*(rt m x:ℤ)+1 := by
  let a := x*x/8
  have h : x*x % 8=1 := by
    obtain ⟨q,hq⟩ : ∃ q : ℕ, x=2*q+1 := ⟨x/2,by omega⟩
    rw [hq,show (2*q+1)*(2*q+1)=8*(q*(q+1)/2)+1 by
      have ht : 2 ∣ q*(q+1) := Nat.two_dvd_mul_add_one q
      have hu := Nat.mul_div_cancel' ht
      nlinarith]
    omega
  have hq : (x:ℤ)^2=8*(a:ℤ)+1 := by
    have hh : x*x=8*a+1 := by unfold a;omega
    rw [sq];exact_mod_cast hh
  change _=8*((a % m:ℕ):ℤ)+1
  rw [hq,Int.natCast_emod]
  have hh : (8*(a:ℤ)+1) ≡ 8*(a % m:ℤ)+1 [ZMOD 8*m] := by
    have he : (a:ℤ) ≡ (a:ℤ) % m [ZMOD m] := by simp [Int.ModEq]
    exact he.mul_left'.add (Int.ModEq.refl _)
  unfold Int.ModEq at hh
  rw [hh,Int.emod_eq_of_lt]
  · have := Int.emod_nonneg (a:ℤ) (show (m:ℤ)≠0 by omega)
    omega
  have := Int.emod_lt_of_pos (a:ℤ) (show (0:ℤ) < m by omega)
  omega

theorem Pitch.residue (h : Pitch m d) {a : ℤ} (ha : a % 2=1)
    (he : a ≡ x [ZMOD d]) : a^2 % (8*m)=8*(rt m x:ℤ)+1 :=
  Eq.trans (h.square ha he) (rt_sq h.pos (h.odd ha he))

theorem Fits.total (hf : Fits d v x y z) (hp : Pitch m d) (hv : v.mass % 8=3) :
    v.mass = 8*((m:ℤ)*hit (8*m) v + sum m x y z)+3 := by
  obtain ⟨hx,hy,hz⟩ := odd_coordinates hv
  have hh := Triad.total (8*m) v
  rw [hp.residue hx hf.hx,hp.residue hy hf.hy,hp.residue hz hf.hz] at hh
  change _=8*((m:ℤ)*hit (8*m) v+((rt m x+rt m y+rt m z:ℕ):ℤ))+3
  push_cast
  linarith

theorem Case.miss (h : Case m n L s b r) (hp : Pitch m d)
    (hf : Fits d v x y z) (hv : v.mass=(s:ℤ)^2*L) :
    Local.miss m b x y z=true := by
  have ho : v.mass % 8=3 := by rw [hv,h.total];omega
  have he : sum m x y z≠b := by
    intro hi
    have ht := hf.total hp ho
    rw [hi,hv,h.total] at ht
    have eq : (m:ℤ)*hit (8*m) v = (m:ℤ)*n := by linarith
    have hm : (m:ℤ)≠0 := by have := hp.pos;omega
    exact h.no (hit_rep ho (mul_left_cancel₀ hm eq))
  simp only [Local.miss,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq]; exact he

theorem Case.phase (h : Case m n L s b r) (hp : Pitch m d)
    (hf : Fits d v x y z) (hv : v.mass=L) : sum m x y z % m=r := by
  have ht := hf.total hp (by rw [hv]; exact h.odd)
  let u : ℤ := sum m x y z
  have he : L ≡ 8*u+3 [ZMOD 8*m] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-hit (8*m) v,by dsimp only [u];linarith⟩
  have hh : u ≡ u % m [ZMOD m] := by simp [Int.ModEq]
  have hl : L ≡ 8*(u % m)+3 [ZMOD 8*m] := he.trans (hh.mul_left'.add (Int.ModEq.refl _))
  unfold Int.ModEq at hl
  have hm : (0:ℤ) < m := by exact_mod_cast hp.pos
  have hx := Int.emod_nonneg u hm.ne'
  have hy := Int.emod_lt_of_pos u hm
  rw [h.norm,Int.emod_eq_of_lt (by omega) (by omega)] at hl
  change (((sum m x y z) % m:ℕ))=r
  have ht' : u % m=(r:ℤ) := by omega
  dsimp only [u] at ht'
  rw [← Int.natCast_emod] at ht'
  exact_mod_cast ht'

end Triad.Local

namespace Triad
def V.spin (v : V) : V := ⟨v.y,v.z,v.x⟩
def V.exchange (v : V) : V := ⟨v.y,v.x,v.z⟩
def V.negX (v : V) : V := ⟨-v.x,v.y,v.z⟩

theorem mass_spin (v : V) : v.spin.mass=v.mass := by unfold V.mass V.spin;ring
theorem mass_exchange (v : V) : v.exchange.mass=v.mass := by unfold V.mass V.exchange;ring
theorem mass_negX (v : V) : v.negX.mass=v.mass := by simp [V.negX,V.mass]

def wheel (s : ℤ) (v : V) : V :=
  ⟨5*v.x,3*v.y+4*s*v.z,4*v.y-3*s*v.z⟩
theorem mass_wheel {s : ℤ} (hs : Sign s) (v : V) : (wheel s v).mass=25*v.mass := by
  rcases hs with rfl|rfl <;> simp only [V.mass,wheel] <;> ring

namespace Local
variable {m n d s b r x y z : ℕ} {L : ℤ} {v : V}
variable (h : Case m n L s b r) (p : Pitch m d)
include p in
theorem Pitch.pad : (0:ℤ) ≡ 32*m [ZMOD d] := by
  rw [Int.modEq_iff_dvd,sub_zero]
  exact p.four.trans ⟨8,by ring⟩

theorem Fits.neg {x D : ℕ} {a : ℤ} (hx : a ≡ x [ZMOD d]) (h : x≤D)
    (hD : (d:ℤ) ∣ D) : -a ≡ ((D-x:ℕ):ℤ) [ZMOD d] := by
  rw [Int.natCast_sub h]
  have he := (Int.modEq_zero_iff_dvd.mpr hD).symm.sub hx
  simpa only [zero_sub] using he

theorem Fits.spin (w : Fits d v x y z) : Fits d v.spin y z x := ⟨w.hy,w.hz,w.hx⟩

include h p in
theorem Case.mix (hs : s=3) (hv : v.mass=L) (hf : Fits d v x y z)
    (hx : x≤4*m) (hy : y≤4*m) (hz : z≤4*m) : Local.mix m b x y z=true := by
  subst s
  have hv' : v.bend.mass=(3:ℤ)^2*L := by rw [mass_bend,hv]; norm_num
  have pad := p.pad
  have u := ((hf.hx.add hf.hy).add hf.hz).mul_left 2
  have one {a : ℤ} {i : ℕ} (e : a ≡ i [ZMOD d]) :
      3*a-2*(v.x+v.y+v.z) ≡ ((3*i+32*m-2*(x+y+z):ℕ):ℤ) [ZMOD d] := by
    rw [Int.natCast_sub (by omega)]
    push_cast
    simpa only [add_zero] using ((e.mul_left 3).add pad).sub u
  apply h.miss p _ hv'
  constructor
  · rw [show v.bend.x=3*v.x-2*(v.x+v.y+v.z) by simp only [V.bend]; ring]
    exact one hf.hx
  · rw [show v.bend.y=3*v.y-2*(v.x+v.y+v.z) by simp only [V.bend]; ring]
    exact one hf.hy
  rw [show v.bend.z=3*v.z-2*(v.x+v.y+v.z) by simp only [V.bend]; ring]
  exact one hf.hz

include h p in
theorem Case.test3 (hs : s=3) (hv : v.mass=L) (w : Mark d v x y z) :
    Local.test3 m b x y z=true := by
  have hx := w.bx.2.le.trans p.bound.2
  have hy := w.by'.2.le.trans p.bound.2
  have hz := w.bz.2.le.trans p.bound.2
  have gy := Fits.neg w.hy hy (by simpa using p.four)
  have gz := Fits.neg w.hz hz (by simpa using p.four)
  simp only [Local.test3,Bool.and_eq_true]
  refine ⟨⟨⟨h.mix p hs hv w.toFits hx hy hz,?_⟩,?_⟩,?_⟩
  · exact h.mix p (v:=⟨v.x,-v.y,v.z⟩) hs (by simpa [V.mass] using hv)
      ⟨w.hx,gy,w.hz⟩ hx (Nat.sub_le _ _) hz
  · exact h.mix p (v:=⟨v.x,v.y,-v.z⟩) hs (by simpa [V.mass] using hv)
      ⟨w.hx,w.hy,gz⟩ hx hy (Nat.sub_le _ _)
  exact h.mix p (v:=⟨v.x,-v.y,-v.z⟩) hs (by simpa [V.mass] using hv)
    ⟨w.hx,gy,gz⟩ hx (Nat.sub_le _ _) (Nat.sub_le _ _)

include h p in
theorem Case.duo (hs : s=5) (hv : v.mass=L) (w : Fits d v x y z)
    (_hy : y≤4*m) (hz : z≤4*m) : Local.duo m b x y z=true := by
  subst s
  have gg (u : ℤ) (hu : Sign u) : (wheel u v).mass=(5:ℤ)^2*L := by
    rw [mass_wheel hu,hv];norm_num
  have pad := p.pad
  have e : 3*v.y ≡ ((32*m+3*y:ℕ):ℤ) [ZMOD d] := by
    push_cast
    simpa using pad.add (w.hy.mul_left 3)
  have f : 4*v.y ≡ ((32*m+4*y:ℕ):ℤ) [ZMOD d] := by
    push_cast
    simpa using pad.add (w.hy.mul_left 4)
  change (Local.miss m b (5*x) (32*m+3*y+4*z) (32*m+4*y-3*z) &&
    Local.miss m b (5*x) (32*m+3*y-4*z) (32*m+4*y+3*z)) = true
  rw [Bool.and_eq_true]
  constructor
  · apply h.miss p _ (gg 1 (Or.inl rfl))
    constructor
    · change 5*v.x ≡ ((5*x:ℕ):ℤ) [ZMOD d]
      push_cast;exact w.hx.mul_left 5
    · simp only [wheel,mul_one,Int.natCast_add,Int.natCast_mul]
      simpa using e.add (w.hz.mul_left 4)
    rw [Int.natCast_sub (by omega)]
    simpa [wheel] using f.sub (w.hz.mul_left 3)
  apply h.miss p _ (gg (-1) (Or.inr rfl))
  constructor
  · simpa [wheel] using w.hx.mul_left 5
  · rw [Int.natCast_sub (by omega)]
    simpa [wheel,sub_eq_add_neg] using e.sub (w.hz.mul_left 4)
  simpa [wheel,sub_eq_add_neg] using f.add (w.hz.mul_left 3)

include h p in
theorem Case.raw (hv : v.mass=L) (w : Mark d v x y z) : Local.raw m s b r x y z=true := by
  have hx := w.bx.2.le.trans p.bound.2
  have hy := w.by'.2.le.trans p.bound.2
  have hz := w.bz.2.le.trans p.bound.2
  simp only [Local.raw,Bool.and_eq_true,Nat.beq_eq]
  refine ⟨⟨?_,?_⟩,h.phase p w.toFits hv⟩
  · have he : (sc s v).mass=(s:ℤ)^2*L := by rw [mass_sc,hv]
    apply h.miss p _ he
    change Fits d (sc s v) (s*x) (s*y) (s*z)
    constructor
    · simpa [sc] using w.hx.mul_left (s:ℤ)
    · simpa [sc] using w.hy.mul_left (s:ℤ)
    · simpa [sc] using w.hz.mul_left (s:ℤ)
  split
  next he =>
    simp only [Local.test5,Bool.and_eq_true]
    refine ⟨⟨h.duo p he hv w.toFits hy hz,?_⟩,?_⟩
    · exact h.duo p he ((mass_spin v).trans hv) w.toFits.spin hz hx
    exact h.duo p he ((mass_spin v.spin).trans ((mass_spin v).trans hv)) w.toFits.spin.spin hx hy
  split
  next he => exact h.test3 p he hv w
  rfl

end Local
end Triad

namespace Triad.Local
variable {m n d s b r x y z : ℕ} {L a j : ℤ} {v w : V}

theorem lift_sum (u : ℤ) {h : ℕ} (_hd : 0 < d) (hg : 3*u ≡ h [ZMOD d]) :
    ∃ H : ℕ, (H=h ∨ H=h+d ∨ H=h+2*d) ∧ H % 3=0 ∧ u ≡ ((H/3:ℕ):ℤ) [ZMOD d] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hg.symm
  let i := t % 3
  have hi : i=0 ∨ i=1 ∨ i=2 := by unfold i;omega
  have hn : (i:ℤ)=(i.toNat:ℤ) := by omega
  let H := h+i.toNat*d
  have hh : 3*u=(H:ℤ)+3*(d:ℤ)*(t/3) := by
    have hu : i+3*(t/3)= t := by unfold i;omega
    show 3*u= ((h+i.toNat*d:ℕ):ℤ)+_
    push_cast
    rw [←hn]
    linear_combination ht - (d:ℤ)*hu
  change 3*u = (H:ℤ)+3*(d:ℤ)*(t/3) at hh
  refine ⟨H,?_,by rw [mul_assoc] at hh;omega,?_⟩
  · rcases hi with he|he|he <;> simp [H,he] <;> omega
  rw [Int.modEq_iff_dvd]
  refine ⟨-(t/3),?_⟩
  rw [mul_assoc] at hh
  rw [mul_neg]
  omega

theorem mark_step {u a : ℤ} {H : ℕ} (_hd : 0 < d) (_hx : x<d)
    (he : a ≡ x [ZMOD d]) (hH : H<5*d) (hu : u ≡ ((H/3:ℕ):ℤ) [ZMOD d]) :
    a-2*u ≡ (step d (H/3) x:ℤ) [ZMOD d] := by
  have h : (0:ℤ) ≡ 4*d [ZMOD d] := by
    rw [Int.modEq_iff_dvd,sub_zero]
    exact dvd_mul_left _ _
  have t := (he.add h).sub (hu.mul_left 2)
  rw [add_zero] at t
  refine t.trans ?_
  change _ ≡ (((x+4*d-2*(H/3)) % d:ℕ):ℤ) [ZMOD d]
  rw [Int.natCast_emod,Int.natCast_sub (by omega)]
  push_cast
  simp [Int.ModEq]

theorem Pitch.step_pos (p : Pitch m d) {a : ℤ} {H : ℕ}
    (h : a ≡ (step d H x:ℤ) [ZMOD d]) (ho : a % 2=1) :
    0 < step d H x ∧ step d H x < d := by
  have ht := p.odd ho h
  exact ⟨by omega,Nat.mod_lt _ p.bound.1⟩

theorem branch_hit (p : Pitch m d) (hv : Mark d v x y z) (hw : w.mass % 8=3)
    (e : v.bend=sc 3 w) :
    ∃ a b c, Mark d w a b c ∧ ∀ f : Pred, f a b c=true → branch d x y z f=true := by
  simp only [V.bend,sc,V.mk.injEq] at e
  let u := (v.x+v.y+v.z)/3
  have he : 3*u=v.x+v.y+v.z := by unfold u;omega
  have ha : w.x=v.x-2*u := by omega
  have hb : w.y=v.y-2*u := by omega
  have hc : w.z=v.z-2*u := by omega
  have g : 3*u ≡ ((x+y+z:ℕ):ℤ) [ZMOD d] := by
    rw [he]
    push_cast
    exact (hv.hx.add hv.hy).add hv.hz
  obtain ⟨H,hH,hdiv,hu⟩ := lift_sum u p.bound.1 g
  have ht : H<5*d := by have := hv.bx;have := hv.by';have := hv.bz;omega
  obtain ⟨h₁,h₂,h₃⟩ := odd_coordinates hw
  have ha' : w.x ≡ (step d (H/3) x:ℤ) [ZMOD d] := ha ▸ mark_step p.bound.1 hv.bx.2 hv.hx ht hu
  have hb' : w.y ≡ (step d (H/3) y:ℤ) [ZMOD d] := hb ▸ mark_step p.bound.1 hv.by'.2 hv.hy ht hu
  have hc' : w.z ≡ (step d (H/3) z:ℤ) [ZMOD d] := hc ▸ mark_step p.bound.1 hv.bz.2 hv.hz ht hu
  refine ⟨_,_,_,⟨⟨ha',hb',hc'⟩,p.step_pos ha' h₁,p.step_pos hb' h₂,p.step_pos hc' h₃⟩,?_⟩
  intro f hf
  have ht : via d x y z f H=true :=
    Bool.and_eq_true_iff.mpr ⟨(Nat.beq_eq).mpr hdiv,hf⟩
  change ((via d x y z f (x+y+z) || via d x y z f (x+y+z+d)) || via d x y z f (x+y+z+2*d))=true
  simp only [Bool.or_eq_true]
  rcases hH with rfl | rfl | rfl <;> tauto

def sg (d : ℕ) (a : ℤ) (x : ℕ) : ℕ := if a=1 then x else d-x

theorem reorient {c : ℤ} (hc : c ≡ x [ZMOD d]) (hx : 0<x ∧ x<d)
    (ha : Sign a) :
    a*c ≡ (sg d a x:ℤ) [ZMOD d] ∧ 0 < sg d a x ∧ sg d a x<d := by
  rcases ha with rfl | rfl
  · simpa [sg] using And.intro hc hx
  simpa [sg] using And.intro (Fits.neg (D:=d) hc hx.2.le (dvd_refl _))
    (show 0<d-x ∧ d-x<d by omega)

theorem Mark.flip (h : Mark d v x y z) (ha : Sign a) (hj : Sign j) :
    Mark d (v.flip a j) x (sg d a y) (sg d j z) :=
  ⟨⟨h.hx,(reorient h.hy h.by' ha).1,(reorient h.hz h.bz hj).1⟩,h.bx,
    (reorient h.hy h.by' ha).2,(reorient h.hz h.bz hj).2⟩

theorem bend_flip (ha : Sign a) (hj : Sign j) (e : swing a j v=sc 3 w) :
    (v.flip a j).bend=sc 3 (w.flip a j) := by
  have h := congrArg (V.flip a j) e
  rw [swing,self_flip ha hj] at h
  rw [h]
  simp only [sc,V.flip]
  congr 1 <;> ring

theorem forks_true (p : Pitch m d) (hv : Sphere L v) (ho : L % 8=3) (h : Mark d v x y z)
    (f : Pred) (good : ∀ u, Sphere L u → ∀ a b c, Mark d u a b c → f a b c=true) :
    forks d x y z f=true := by
  have go {u i : ℤ} (hu : Sign u) (hi : Sign i) (he : Live u i v) :
      branch d x (sg d u y) (sg d i z) f=true := by
    obtain ⟨w,e⟩ := he.next
    have hw := hv.next hu hi e
    have hf : Sphere L (w.flip u i) := by
      have hm : (w.flip u i).mass=L := (mass_flip hu hi w).trans hw.mass
      refine ⟨hm,?_,hw.split⟩
      intro l hl hd
      apply hw.free l hl
      have hh : Div l ((w.flip u i).flip u i) :=
        ⟨hd.1,dvd_mul_of_dvd_right hd.2.1 _,dvd_mul_of_dvd_right hd.2.2 _⟩
      rw [self_flip hu hi] at hh
      exact hh
    obtain ⟨a,b,c,he,hg⟩ := branch_hit p (h.flip hu hi) (hf.mass ▸ ho) (bend_flip hu hi e)
    exact hg f (good _ hf _ _ _ he)
  have us : Sign 1 := Or.inl rfl
  have vs : Sign (-1) := Or.inr rfl
  have a := go us us
  have b := go vs us
  have c := go us vs
  have d' := go vs vs
  simp only [sg,ite_true,show (-1:ℤ)≠1 by decide,ite_false] at a b c d'
  have hed := all_directions v (by rw [hv.mass];exact hv.split)
  unfold forks two
  grind

theorem Case.ready (h : Case m n L s b r) (p : Pitch m d) (fuel : ℕ)
    (hv : Sphere L v) (hf : Mark d v x y z) :
    Local.ready m d s b r fuel x y z=true := by
  induction fuel generalizing v x y z with
  | zero => exact h.raw p hv.mass hf
  | succ u ih =>
    rw [Local.ready,Bool.and_eq_true]
    exact ⟨h.raw p hv.mass hf,forks_true p hv h.odd hf _ (fun _ h₁ _ _ _ h₂ => ih h₁ h₂)⟩

end Triad.Local

namespace Triad.Local

def centered (m k : ℕ) (a : ℤ) : ℤ :=
  let r := (k*a+2*m) % (4*m)
  if r=0 then 0 else r-2*m

def shrink (m k : ℕ) (v : V) : V :=
  ⟨centered m k v.x,centered m k v.y,centered m k v.z⟩

def Regular (m k : ℕ) (v : V) :=
  0 < (shrink m k v).mass ∧
    ∀ s t, Sign s → Sign t → ∀ w, swing s t v=sc 3 w →
      swing s t (shrink m k v)=sc 3 (shrink m k w)

variable {m k d x y z : ℕ} {a j L : ℤ} {v w : V}

theorem centered_bound (hm : 0 < m) (k : ℕ) (x : ℤ) :
    -(2*(m:ℤ)) < centered m k x ∧ centered m k x < 2*m := by
  have hd : (0:ℤ)<4*m := by omega
  have := Int.emod_nonneg ((k:ℤ)*x+2*m) hd.ne'
  have := Int.emod_lt_of_pos ((k:ℤ)*x+2*m) hd
  simp only [centered]
  split <;> omega

theorem shrink_bound (hm : 0 < m) (k : ℕ) (v : V) : (shrink m k v).mass < 12*(m:ℤ)^2 := by
  have he (a : ℤ) : (centered m k a)^2<4*(m:ℤ)^2 := by
    obtain ⟨hl,hh⟩ := centered_bound hm k a
    nlinarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hh)]
  unfold shrink V.mass
  linarith [he v.x,he v.y,he v.z]

theorem centered_zero (hm : 0 < m) (x : ℤ) : centered m 0 x=0 := by
  simp [centered,Int.emod_eq_of_lt (show (0:ℤ)≤2*m by omega) (show (2:ℤ)*m<4*m by omega)]

theorem centered_neg (m k : ℕ) (a : ℤ) : centered m k (-a)= -centered m k a := by
  by_cases hm : m=0
  · simp [hm,centered];split <;> simp
  have he : (k:ℤ)*(-a)+2*m= -((k:ℤ)*a+2*m)+4*m := by ring
  have hx : (4:ℤ)*m≠0 := by omega
  simp only [centered]
  rw [he,Int.add_emod_right,Int.neg_emod,Int.natCast_natAbs,abs_of_pos (by omega : (0:ℤ)<4*m)]
  have hg := Int.emod_lt_of_pos ((k:ℤ)*a+2*m) (by omega : (0:ℤ)<4*m)
  simp only [Int.dvd_iff_emod_eq_zero]
  split_ifs <;> omega

theorem shrink_flip (ha : Sign a) (hj : Sign j) (m k : ℕ) (v : V) :
    shrink m k (v.flip a j)=(shrink m k v).flip a j := by
  rcases ha with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [shrink,V.flip,centered_neg]

theorem center_spec {u : ℤ} (hk : (4:ℤ)*m ∣ (d:ℤ)*k)
    (hf : u ≡ x [ZMOD d]) : centered m k u=(center m k x:ℤ)-2*m := by
  have hg : (k:ℤ)*u ≡ (k:ℤ)*x [ZMOD 4*m] :=
    Int.ModEq.of_dvd (by simpa only [mul_comm] using hk : 4*(m:ℤ) ∣ (k:ℤ)*d) hf.mul_left'
  have hl := hg.add (Int.ModEq.refl (2*(m:ℤ)))
  unfold Int.ModEq at hl
  simp only [centered]
  rw [hl]
  change _= ((if Nat.beq ((k*x+2*m) % (4*m)) 0 then 2*m else (k*x+2*m) % (4*m):ℕ):ℤ)-2*m
  let g := (k*x+2*m) % (4*m)
  have he : (g:ℤ)=((k:ℤ)*x+2*m) % (4*m) := by dsimp only [g];push_cast; rfl
  rw [←he]
  change (if (g:ℤ)=0 then 0 else (g:ℤ)-2*m) = ((if Nat.beq g 0 then 2*m else g:ℕ):ℤ)-2*m
  simp only [Nat.beq_eq,Int.natCast_eq_zero]
  split <;> simp

theorem Mark.positive (h : Mark d v x y z) (hk : (4:ℤ)*m ∣ (d:ℤ)*k)
    (ht : nonzero m k x y z=true) : 0 < (shrink m k v).mass := by
  simp only [shrink,V.mass,center_spec hk h.hx,center_spec hk h.hy,center_spec hk h.hz]
  simp only [nonzero,Bool.not_eq_true',←Bool.not_eq_true,Bool.and_eq_true,Nat.beq_eq] at ht
  have he (a : ℕ) (ha : a≠2*m) : 0<((a:ℤ)-2*m)^2 := sq_pos_of_ne_zero (by omega)
  by_cases hx : center m k x=2*m
  · by_cases hy : center m k y=2*m
    · have hz := he _ (show center m k z≠2*m from fun hj => ht ⟨⟨hx,hy⟩,hj⟩)
      linarith [sq_nonneg ((center m k x:ℤ)-2*m),sq_nonneg ((center m k y:ℤ)-2*m)]
    linarith [he _ hy,sq_nonneg ((center m k x:ℤ)-2*m),sq_nonneg ((center m k z:ℤ)-2*m)]
  linarith [he _ hx,sq_nonneg ((center m k y:ℤ)-2*m),sq_nonneg ((center m k z:ℤ)-2*m)]

theorem Mark.rotate {u i j : ℕ} (h : Mark d v x y z) (g : Mark d w u i j)
    (hk : (4:ℤ)*m ∣ (d:ℤ)*k) (hh : commutes m k x y z u i j=true) :
    (shrink m k v).bend=sc 3 (shrink m k w) := by
  simp only [V.bend,shrink,sc,V.mk.injEq,center_spec hk h.hx,center_spec hk h.hy,
    center_spec hk h.hz,center_spec hk g.hx,center_spec hk g.hy,center_spec hk g.hz]
  simp only [commutes,coord,Bool.and_eq_true,Nat.beq_eq] at hh
  change (center m k x+12*m=2*(center m k y+center m k z)+3*center m k u ∧
    center m k y+12*m=2*(center m k x+center m k z)+3*center m k i) ∧
    center m k z+12*m=2*(center m k x+center m k y)+3*center m k j at hh
  omega

theorem Sphere.flip (hv : Triad.Sphere L v) (ha : Sign a) (hj : Sign j) :
    Triad.Sphere L (v.flip a j) := by
  refine ⟨(mass_flip ha hj v).trans hv.mass,?_,hv.split⟩
  intro q hq hd
  apply hv.free q hq
  have hh : Div q ((v.flip a j).flip a j) :=
    ⟨hd.1,dvd_mul_of_dvd_right hd.2.1 _,dvd_mul_of_dvd_right hd.2.2 _⟩
  rw [self_flip ha hj] at hh
  exact hh

end Triad.Local

namespace Triad.Local

structure Job (m n d s b r k fuel : ℕ) (L : ℤ) : Prop extends Case m n L s b r where
  pitch : Pitch m d
  period : (4:ℤ)*m ∣ (d:ℤ)*k
  split : L % 3=2 ∨ k=0 ∧ fuel=0

variable {m n d s b r x y z k fuel : ℕ} {L a j : ℤ} {v w : V}

theorem Job.along (h : Job m n d s b r k fuel L) (hv : Sphere L v)
    (hv' : Mark d v x y z) (ha : Sign a) (hj : Sign j) (e : swing a j v=sc 3 w)
    (he : Local.along m d k (Local.ready m d s b r fuel) x (sg d a y) (sg d j z)=true) :
    swing a j (shrink m k v)=sc 3 (shrink m k w) := by
  have hw := Sphere.flip (hv.next ha hj e) ha hj
  obtain ⟨u,i,l,hf,hg⟩ := branch_hit h.pitch (hv'.flip ha hj) (hw.mass ▸ h.odd) (bend_flip ha hj e)
  have hb := h.toCase.ready h.pitch fuel hw hf
  have hx : commutes m k x (sg d a y) (sg d j z) u i l=true := by
    by_contra hc
    have ht := hg (fun q t r' => Local.ready m d s b r fuel q t r' &&
        !(commutes m k x (sg d a y) (sg d j z) q t r')) (by simp [hb,hc])
    unfold Local.along at he
    rw [ht] at he
    contradiction
  have hw' := (hv'.flip ha hj).rotate hf h.period hx
  rw [shrink_flip ha hj,shrink_flip ha hj] at hw'
  rw [swing,hw']
  have hc (u : V) : (sc 3 u).flip a j=sc 3 (u.flip a j) := by
    simp only [sc,V.flip];congr 1 <;> ring
  rw [hc,self_flip ha hj]

theorem Job.regular (h : Job m n d s b r k fuel L) (hv : v.mass=L) (hf : Free v)
    (t : Mark d v x y z) (hc : check m d s b r k fuel x y z=true) : Regular m k v := by
  have hr : Local.ready m d s b r fuel x y z=true := by
    rcases h.split with hd | ⟨_,e⟩
    · exact h.toCase.ready h.pitch _ ⟨hv,hf,hd⟩ t
    rw [e,Local.ready]
    exact h.toCase.raw h.pitch hv t
  simp only [check,valid,hr,not_true_eq_false,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨ht,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hc
  have hm := t.positive h.period ht
  have hs : L % 3=2 := by
    rcases h.split with h'|⟨rfl,_⟩
    · exact h'
    simp [shrink,centered_zero h.pos,V.mass] at hm
  have hu : Sphere L v := ⟨hv,hf,hs⟩
  refine ⟨hm,?_⟩
  intro a j ha hj w e
  apply h.along hu t ha hj e
  rcases ha with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp only [sg,ite_true,show (-1:ℤ)≠1 by decide,ite_false] <;> assumption

theorem Job.finish (h : Job m n d s b r k fuel L) (hl : 12*(m:ℤ)^2<L)
    (gg : ∀ v : V, v.mass=L → Free v → Regular m k v) : False := by
  obtain ⟨v,hv,he⟩ := three (L:=L) (by nlinarith [sq_nonneg (m:ℤ)]) h.odd
  have ht := (gg v he hv).1
  rcases h.split with hs|⟨rfl,_⟩
  · exact short_impossible ⟨he,hv,hs⟩ (shrink m k) ht ((shrink_bound h.pos k v).trans hl)
      (fun u hu => (gg u hu.mass hu.free).2)
  simp [shrink,centered_zero h.pos,V.mass] at ht

end Triad.Local

end A256544ProblemProof
