import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1

noncomputable section

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Tiles blob 4670bf8a559df80f96bbdb7b300e95f4df5e6eb6.
Changes: accepted Window vocabulary and explicit ordinary arithmetic.
-/

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window MeasureTheory

structure Tile (P : Palette) (a : ℝ) where
  i : Fin (P.n + 1)
  ok :
    let r := i.val * P.period - P.wrap a
    max r 0 < min (r + P.period) width

namespace Tile

variable {P : Palette} {a : ℝ}

theorem inj : Function.Injective (i (P:=P) (a:=a)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases h
  rfl

instance : Fintype (Tile P a) := Fintype.ofInjective i inj

theorem card : Fintype.card (Tile P a) ≤ P.n + 1 := by
  simpa using Fintype.card_le_of_injective (@i P a) inj

variable (t : Tile P a)

def base := t.i.val * P.period - P.wrap a
def lo := max t.base 0
def hi := min (t.base + P.period) width
def start := t.lo - t.base
def tile := Set.Ioc t.lo t.hi

theorem len : 0 < t.hi-t.lo ∧ t.hi-t.lo ≤ P.period := by
  have h : t.lo < t.hi := t.ok
  have hl : t.base ≤ t.lo := le_max_left _ _
  have hh : t.hi ≤ t.base+P.period := min_le_left _ _
  exact ⟨sub_pos.mpr h, by linarith only [hl,hh]⟩

theorem start_mem : 0 ≤ t.start ∧ t.start ≤ width := by
  have h : t.lo < t.hi := t.ok
  have hl : t.base ≤ t.lo := le_max_left _ _
  have hh : t.hi ≤ t.base+P.period := min_le_left _ _
  unfold start
  exact ⟨sub_nonneg.mpr hl, by linarith only [h,hh,P.period_le]⟩

theorem mem {x} (h : x ∈ t.tile) : x ∈ band ∧ P.wrap (x + a) = x - t.base := by
  change t.lo < x ∧ x ≤ t.hi at h
  have hz₀ : 0 ≤ t.lo := le_max_right _ _
  have hz₁ : t.hi ≤ width := min_le_right _ _
  have hl : t.base ≤ t.lo := le_max_left _ _
  have hh : t.hi ≤ t.base+P.period := min_le_left _ _
  refine ⟨⟨hz₀.trans_lt h.1,h.2.trans hz₁⟩, ?_⟩
  obtain ⟨-,z,hz⟩ := (toIocMod_eq_iff P.period_pos).mp
    (show toIocMod P.period_pos 0 a = P.wrap a from rfl)
  apply (toIocMod_eq_iff P.period_pos).mpr
  refine ⟨⟨by linarith only [hl,h.1], by linarith only [hh,h.2]⟩,
    z + t.i.val, ?_⟩
  rw [zsmul_eq_mul] at hz ⊢
  push_cast
  unfold base
  linarith only [hz]

theorem separate (u : Tile P a) {x} (ht : x ∈ t.tile) (hu : x ∈ u.tile) : t = u := by
  apply inj
  apply Fin.ext
  have he : t.base = u.base := by linarith only [(t.mem ht).2,(u.mem hu).2]
  unfold base at he
  have hmul : (t.i.val:ℝ)*P.period = (u.i.val:ℝ)*P.period := by
    linarith only [he]
  exact_mod_cast (mul_right_cancel₀ P.period_pos.ne' hmul)

theorem nper (P : Palette) : P.n * P.period = width := by
  unfold Palette.period
  have hn : (P.n:ℝ) ≠ 0 := (lt_of_lt_of_le zero_lt_one P.n_real).ne'
  field_simp [hn] <;> ring

theorem cover (P : Palette) (a : ℝ) {x} (hx : x ∈ band) : ∃ t : Tile P a, x ∈ t.tile := by
  change 0 < x ∧ x ≤ width at hx
  have ha : 0 < P.wrap a ∧ P.wrap a ≤ P.period := P.wrap_mem a
  have hp := P.period_pos
  let y := (x+P.wrap a)/P.period
  have hy : 0 < y := div_pos (add_pos hx.1 ha.1) hp
  let n := ⌈y⌉₊ - 1
  have hc : 1 ≤ ⌈y⌉₊ := Nat.one_le_ceil_iff.mpr hy
  have hn : n+1 = ⌈y⌉₊ := Nat.sub_add_cancel hc
  have hlt : n < ⌈y⌉₊ := by omega
  have h₀ : (n:ℝ)*P.period < x+P.wrap a :=
    (lt_div_iff₀ hp).mp (Nat.lt_ceil.mp hlt)
  have hncast : (n:ℝ)+1 = (⌈y⌉₊:ℝ) := by exact_mod_cast hn
  have h₁ : x+P.wrap a ≤ ((n:ℝ)+1)*P.period := by
    apply (div_le_iff₀ hp).mp
    change y ≤ _
    rw [hncast]
    exact Nat.le_ceil _
  have hyb : y ≤ (P.n:ℝ)+1 := by
    apply (div_le_iff₀ hp).mpr
    rw [add_mul,nper,one_mul]
    linarith only [hx.2,ha.2]
  have hcb : ⌈y⌉₊ ≤ P.n+1 := by
    apply Nat.ceil_le.mpr
    simpa only [Nat.cast_add,Nat.cast_one] using hyb
  let i : Fin (P.n+1) := ⟨n,by omega⟩
  have h₂ : max (i.val*P.period-P.wrap a) 0 < x := by
    simpa [i,sub_lt_iff_lt_add] using And.intro h₀ hx.1
  have h₃ : x ≤ min (i.val*P.period-P.wrap a+P.period) width := by
    apply le_min
    · change x ≤ (n:ℝ)*P.period-P.wrap a+P.period
      linarith only [h₁]
    · exact hx.2
  exact ⟨⟨i,h₂.trans_le h₃⟩,h₂,h₃⟩

end Tile

structure Scene where
  X : ℝ
  big : 1 ≤ X
  P : Palette
  cap : P.cap ≤ 4*X^4
  count : P.n ≤ exp (2*X)

theorem exp_two {t : ℝ} (ht : t ≤ width) : exp t ≤ 2 := by
  rw [← le_log_iff_exp_le (by norm_num)]
  have hl : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (x:=2) (by norm_num)]
  unfold width at ht
  linarith only [ht,hl]

structure Cell where
  x : ℝ
  a : Style
  m : ℝ
  pos : 0 < m
  σ : ℝ
  sign : σ = 1 ∨ σ = -1

namespace Cell

variable (C : Cell)

def echo (e : Return) : Cell where
  x := C.x - e.gap
  a := C.a
  m := C.m * exp (-e.gap/2)
  pos := mul_pos C.pos (exp_pos _)
  σ := e.ζ * C.σ
  sign := by rcases C.sign with h|h <;> rcases e.sign with k|k <;> simp [h,k]

def box (t : ℝ) := Set.Ioc (t+C.x) (t+C.x+width)

variable (S : Scene)

abbrev Tiles := Tile S.P C.a.1

def strip (t : ℝ) (u : C.Tiles S) : Strip where
  x := t + C.x + u.lo
  ℓ := u.hi - u.lo
  m := C.m * (exp (-u.start) / S.P.norm)
  C := exp (u.start/2) * S.P.c C.a.2
  b := bank S.X * exp (u.start/2)
  σ := C.σ
  pos := u.len.1
  short := u.len.2.trans S.P.period_le
  weight := mul_pos C.pos (div_pos (exp_pos _) S.P.norm_pos)
  clip := mul_pos (exp_pos _) (S.P.mem _).1
  bank := by
    have hE : 1 ≤ exp (u.start/2) :=
      one_le_exp (div_nonneg u.start_mem.1 (by norm_num))
    have hX : 1 ≤ S.X^4 := one_le_pow₀ S.big
    have hc : S.P.c C.a.2 ≤ 4*S.X^4 := (S.P.mem C.a.2).2.trans S.cap
    have he := mul_le_mul_of_nonneg_left hc (exp_pos (u.start/2)).le
    have h1 := one_le_mul_of_one_le_of_one_le hE hX
    unfold Conjectures.Bsd.SeedTests.Window.bank
    nlinarith only [he,h1]
  sign := C.sign

variable (t : ℝ) (u : C.Tiles S)

theorem strip_echo (e : Return) :
    e.Pair (C.strip S t u) ((C.echo e).strip S t u) where
  x := by simp [strip,echo] <;> ring
  ℓ := rfl
  m := by simp [strip,echo] <;> ring
  C := rfl
  b := rfl
  σ := rfl

theorem strip_band (x) : x ∈ (C.strip S t u).band ↔ x-(t+C.x) ∈ u.tile := by
  simp [Strip.band,strip,Tile.tile]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem strip_sub : (C.strip S t u).band ⊆ C.box t := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := (u.mem ((C.strip_band ..).mp hx)).1
  change 0 < x-(t+C.x) at h₁
  change x-(t+C.x) ≤ width at h₂
  change t+C.x < x ∧ x ≤ t+C.x+width
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem strip_sep (v : C.Tiles S) {x}
    (hu : x ∈ (C.strip S t u).band) (hv : x ∈ (C.strip S t v).band) : u = v :=
  u.separate _ ((C.strip_band ..).mp hu) ((C.strip_band ..).mp hv)

theorem strip_cover {x} (hx : x ∈ C.box t) :
    ∃ w, x ∈ (C.strip S t w).band := by
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨w,hw⟩ := Tile.cover S.P C.a.1 (x:=x-(t+C.x)) (by
    change 0 < x-(t+C.x) ∧ x-(t+C.x) ≤ width
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩)
  exact ⟨w,(C.strip_band ..).mpr hw⟩

theorem profiles {x} (hx : x ∈ (C.strip S t u).band) :
    let a := S.P.atStyle (x-(t+C.x)) C.a
    (C.strip S t u).f x = C.m * S.P.f a.1 ∧
    (C.strip S t u).bankAt x = S.P.b S.X a ∧
    (C.strip S t u).clipAt x = S.P.C a := by
  have he : S.P.wrap (x-(t+C.x)+C.a.1) = u.start + (x - (t+C.x+u.lo)) := by
    rw [(u.mem ((C.strip_band ..).mp hx)).2]
    unfold Tile.start
    ring
  simp only [Strip.f,Strip.bankAt,Strip.clipAt,strip,Palette.f,Palette.b,
    Palette.C,Palette.z,Palette.atStyle,Palette.wrap_wrap]
  rw [he,neg_add,neg_sub,add_div,exp_add,exp_add]
  exact ⟨by ring,by ring,by ring⟩

theorem strip_amp :
    (C.strip S t u).m ≤ C.m * 2 := by
  have h : exp (-u.start) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr u.start_mem.1)
  change C.m * (exp (-u.start) / S.P.norm) ≤ _
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀ S.P.norm_pos).mpr (by linarith only [h,S.P.norm_ge])) C.pos.le

theorem strip_bank : (C.strip S t u).b ≤ bank S.X * 2 :=
  mul_le_mul_of_nonneg_left (exp_two (by linarith only [u.start_mem.2,width_pos])) (bank_nonneg _)

theorem strip_C : S.P.c C.a.2 ≤ (C.strip S t u).C :=
  le_mul_of_one_le_left (S.P.mem _).1.le (one_le_exp (div_nonneg u.start_mem.1 (by norm_num)))

theorem strip_short : (C.strip S t u).ℓ ≤ S.P.period := u.len.2

theorem strip_ends :
    t + C.x ≤ (C.strip S t u).x ∧
    (C.strip S t u).x + (C.strip S t u).ℓ ≤ t + C.x + width := by
  simp only [strip,Tile.lo,Tile.hi]
  constructor
  · linarith only [le_max_right u.base (0:ℝ)]
  · linarith only [min_le_right (u.base+S.P.period) width]

end Cell
end OAI.NumberTheory.RankCircuits.Assembly
