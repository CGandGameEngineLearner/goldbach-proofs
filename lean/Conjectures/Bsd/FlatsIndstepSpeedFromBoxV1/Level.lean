import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Dyadic

/-
The level and merger invariants, with explicit dyadic estimates.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Level.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

/-- At a level:
* `d` is the remaining arity logarithm (`h` down to `s`).
* `t` ticks per block (increases by mergers).
* `G` ratio of Tag volume to rail socket bits per tip (also increasing).

Levels are independent of representations; `Stage` links two of them by one
merger step. -/
structure Level (c : Scale) where
  d : ℕ
  t : ℕ
  G : ℕ
  d_low : d ≥ c.s
  d_top : d ≤ c.h
  t_top : t ≤ c.T / c.H
  G_low : G ≥ c.s ^ shield 140
  G_top : G ≤ c.s ^ shield 240
  dBits : ℕ
  tBits : ℕ
  GBits : ℕ
  d_pow : d = 2 ^ dBits
  t_pow : t = 2 ^ tBits
  G_pow : G = 2 ^ GBits

namespace Level

variable {c : Scale} (l : Level c)

/-! Blocks at this level -/

def count := c.T / l.t
abbrev Block := Fin l.count
abbrev Time := Fin l.t

/-- `B`: bits per tip per block -/
def B := l.t * c.P

/-! Tag parameters -/

def n := 2 ^ l.d
def w := l.d * c.s ^ shield 104
def hop := l.n * l.w

/-- Per-block Tag volume. -/
def volume := l.G * l.B

/-- Total Tag volume. -/
def U := l.G * c.E

def calls := l.volume / l.hop

/-! Budgets. Local budgets multiply (per-Tag-bit budget) × (local volume),
except public knob bits are much smaller. -/

/-- Per-block guess bit budget -/
def mass := l.volume * c.r0 ^ shield 10000000

/-- Per-block gate budget -/
def cost := l.volume * c.s ^ 32

/-- Absolute exponent budget -/
def cap := c.r0 ^ shield 100000000 * l.U

/-- Global index bit budget -/
def bits := c.T ^ shield 100 * l.G

/-- Per-block knob bit budget -/
def knob := l.t * l.bits

/-- Global index evaluation gate budget -/
def admin := c.T ^ shield 1000 * l.G

theorem d_strong : l.d ≥ shield 1000000000000000000 * c.dT := by
  rw [shield_eq]
  exact c.s_strong.trans l.d_low

structure Bands : Prop where
  d_min : c.S ≤ l.dBits
  d_max : l.dBits ≤ c.dp * 10000
  t_max : l.tBits + c.dH ≤ c.dT
  g_min : c.S * 140 ≤ l.GBits
  g_max : l.GBits ≤ c.S * 240

theorem bands : l.Bands := by
  have h₁ := l.d_low
  have h₂ := l.d_top
  have h₃ := (Nat.le_div_iff_mul_le c.lanes_pos).mp l.t_top
  have h₄ := l.G_low
  have h₅ := l.G_top
  rw [l.d_pow, c.s_eq] at h₁
  rw [l.d_pow, c.h_pow] at h₂
  rw [l.t_pow, c.H_eq, c.T_eq, ← pow_add] at h₃
  rw [l.G_pow, c.s_eq, shield_eq, ← pow_mul] at h₄ h₅
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₁,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₃,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₄,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₅⟩

lemma t_pos : 0 < l.t := by rw [l.t_pow]; positivity
lemma d_pos : 0 < l.d := by rw [l.d_pow]; positivity
lemma G_pos : 0 < l.G := by rw [l.G_pow]; positivity
lemma n_pos : 0 < l.n := by unfold n; positivity
lemma w_pos : 0 < l.w := Nat.mul_pos l.d_pos (pow_pos c.s_pos _)
lemma hop_pos : 0 < l.hop := Nat.mul_pos l.n_pos l.w_pos
lemma t_le : l.t ≤ c.T := l.t_top.trans (Nat.div_le_self ..)

def wLog := l.dBits + c.S * 104
def hopLog := l.d + l.wLog
def bLog := l.tBits + c.boxLog
def volLog := l.GBits + l.bLog
def countLog := c.dT - l.tBits
def callLog := l.volLog - l.hopLog
def massLog := l.volLog + c.R0 * 10000000
def costLog := l.volLog + c.S * 32
def bitsLog := c.dT * 100 + l.GBits
def adminLog := c.dT * 1000 + l.GBits
def uLog := l.GBits + c.eLog

lemma w_pow : l.w = 2 ^ l.wLog := by
  rw [w, l.d_pow, c.s_eq, shield_eq, ← pow_mul, ← pow_add]; rfl
lemma hop_pow : l.hop = 2 ^ l.hopLog := by
  rw [hop, n, l.w_pow, ← pow_add]; rfl
lemma B_pow : l.B = 2 ^ l.bLog := by
  rw [B, l.t_pow, c.box_pow, ← pow_add]; rfl
lemma vol_pow : l.volume = 2 ^ l.volLog := by
  rw [volume, l.G_pow, l.B_pow, ← pow_add]; rfl
lemma count_pow : l.count = 2 ^ l.countLog := by
  rw [count, c.T_eq, l.t_pow, expDiv]
  · rfl
  · exact (Nat.le_add_right ..).trans l.bands.t_max
lemma mass_pow : l.mass = 2 ^ l.massLog := by
  rw [mass, l.vol_pow, c.r0_eq, shield_eq, ← pow_mul, ← pow_add]; rfl
lemma cost_pow : l.cost = 2 ^ l.costLog := by
  rw [cost, l.vol_pow, c.s_eq, ← pow_mul, ← pow_add]; rfl
lemma bits_pow : l.bits = 2 ^ l.bitsLog := by
  rw [bits, c.T_eq, shield_eq, l.G_pow, ← pow_mul, ← pow_add]; rfl
lemma admin_pow : l.admin = 2 ^ l.adminLog := by
  rw [admin, c.T_eq, shield_eq, l.G_pow, ← pow_mul, ← pow_add]; rfl
lemma U_pow : l.U = 2 ^ l.uLog := by
  rw [U, l.G_pow, c.e_pow, ← pow_add]; rfl
lemma cap_pow : l.cap = 2 ^ (c.R0 * 100000000 + l.uLog) := by
  rw [cap, c.r0_eq, shield_eq, l.U_pow, ← pow_mul, ← pow_add]

lemma hop_le : l.hopLog ≤ l.volLog := by
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  have hd := l.d_top
  unfold hopLog wLog volLog bLog boxLog
  omega

lemma calls_pow : l.calls = 2 ^ l.callLog := by
  rw [calls, l.vol_pow, l.hop_pow, expDiv l.hop_le]; rfl

lemma calls_full : l.calls * l.hop = l.volume := by
  rw [l.calls_pow, l.hop_pow, l.vol_pow, ← pow_add, callLog, Nat.sub_add_cancel l.hop_le]

lemma count_full : l.count * l.t = c.T := by
  rw [l.count_pow, l.t_pow, c.T_eq, ← pow_add, countLog,
    Nat.sub_add_cancel ((Nat.le_add_right ..).trans l.bands.t_max)]

lemma vol_full : l.count * l.volume = l.U := by
  rw [volume, B, U, c.E_eq, ← l.count_full]
  ring

lemma B_pos : 0 < l.B := by rw [l.B_pow]; positivity
lemma calls_pos : 0 < l.calls := by rw [l.calls_pow]; positivity
lemma count_pos : 0 < l.count := by rw [l.count_pow]; positivity
lemma vol_pos : 0 < l.volume := by rw [l.vol_pow]; positivity
lemma U_pos : 0 < l.U := by rw [l.U_pow]; positivity
lemma callLog_eq : l.callLog + l.hopLog = l.volLog := Nat.sub_add_cancel l.hop_le
lemma cntLog_eq : l.countLog + l.tBits = c.dT :=
  Nat.sub_add_cancel ((Nat.le_add_right ..).trans l.bands.t_max)

end Level

lemma radix_pos (M : ℕ) : 0 < radixD M := by unfold radixD; positivity

lemma slots_pow (c : Scale) : slots c = 2 ^ (c.R0 * 100000) := by
  rw [slots, c.r0_eq, shield_eq, ← pow_mul]

/-- Merge fanout per stage (grids dealt to a bundle) -/
def fanout (c : Scale) := slots c ^ 4

lemma fanout_pow (c : Scale) : fanout c = 2 ^ (c.R0 * 400000) := by
  rw [fanout, slots_pow, ← pow_mul, mul_assoc]
  rfl

lemma fanout_pos (c : Scale) : 0 < fanout c := by rw [fanout_pow]; positivity

/-- One descent stage -/
structure Stage (c : Scale) where
  src : Level c
  dst : Level c
  layout : Layout c
  Q : ℕ
  Q_eq : Q = layout.factor * radixExtra * src.G
  cells : ℕ
  cells_eq : cells = (2 * Q) ^ c.k
  cellsBits : ℕ
  cells_pow : cells = 2 ^ cellsBits
  stride : src.d = radixD c.M * dst.d
  merger : dst.t = fanout c * cells * src.t
  growth : dst.G = 2 ^ shield 100 * src.G

namespace Stage

variable {c : Scale} (s : Stage c)

theorem cells_le : s.cells ≤ c.T := by
  refine le_trans ?_ s.dst.t_le
  rw [s.merger]
  have h := s.src.t_pos
  have g := fanout_pos c
  exact (Nat.le_mul_of_pos_left _ g).trans (Nat.le_mul_of_pos_right _ h)

/-- Box dimensions: level lowered once -/
def focus : Focus c where
  d := s.dst.d
  b := s.dst.n
  w := s.dst.w
  v := 4 * s.src.w
  d_low := s.dst.d_low
  d_top := s.dst.d_top
  bits := s.dst.dBits
  binary := s.dst.d_pow
  b_eq := rfl
  w_eq := rfl
  v_eq := by rw [Level.w, s.stride, mul_assoc]; rfl

theorem focus_d : s.focus.d = s.dst.d := rfl
theorem focus_b : s.focus.b = s.dst.n := rfl
theorem focus_w : s.focus.w = s.dst.w := rfl
theorem focus_v : s.focus.v = 4 * s.src.w := rfl
theorem focus_hop : s.focus.hop = s.dst.hop := rfl

/-- Short calls per call after radix -/
def radSlots := radixSlots (radixD c.M) s.src.n s.dst.n

/-- A short call position (one cell) -/
abbrev Slot := Fin s.src.calls × Fin s.radSlots

/-- Cell's outgoing Tag slots -/
abbrev Wire := s.Slot × Fin (slots c)

/-- Grid positions (cells) -/
abbrev Pos := Fin c.k → Bool × Fin s.Q

lemma card_pos : Nat.card s.Pos = s.cells := by
  rw [s.cells_eq, Nat.card_fun, Nat.card_prod]
  simp

/-- Grid count, = bundle count × fanout -/
def grids := fanout c * s.dst.count

abbrev Grid := Fin s.grids

/-- Distant terminal length -/
def L := c.r ^ 10 * s.Q

theorem d_le : s.dst.d ≤ s.src.d := by
  rw [s.stride]
  exact Nat.le_mul_of_pos_left _ (radix_pos _)

lemma stride_w : s.src.w = radixD c.M * s.dst.w := by
  rw [Level.w, s.stride, mul_assoc]; rfl

lemma rad_full : s.radSlots * s.dst.n = radixExtra * radixD c.M * s.src.n := by
  apply Nat.div_mul_cancel
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ s.d_le) _

lemma cells_pos : 0 < s.cells := by rw [s.cells_pow]; positivity

lemma cells_log : s.cellsBits ≤ c.dT := by
  have h := s.cells_le
  rw [s.cells_pow, c.T_eq] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

lemma merger_log : s.dst.tBits = c.R0 * 400000 + s.cellsBits + s.src.tBits := by
  have h := s.merger
  rw [s.dst.t_pow, fanout_pow, s.cells_pow, s.src.t_pow, ← pow_add, ← pow_add] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) h

lemma growth_log : s.dst.GBits = 100 + s.src.GBits := by
  have h := s.growth
  rw [s.dst.G_pow, shield_eq, s.src.G_pow, ← pow_add] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) h

lemma stride_log : s.src.dBits = 10000 * c.M - 1 + s.dst.dBits := by
  have h := s.stride
  rw [s.src.d_pow, radixD, shield_eq, s.dst.d_pow, ← pow_add] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) h

/-- Short call slots measured at destination width: volume multiplied by a constant -/
lemma short_volume :
    Nat.card s.Slot * s.dst.hop = radixExtra * s.src.volume := by
  rw [Slot, Nat.card_prod, Nat.card_fin, Nat.card_fin, Level.hop,
    ← s.src.calls_full, Level.hop, s.stride_w]
  calc
    _ = s.src.calls * (s.radSlots * s.dst.n) * s.dst.w := by ring
    _ = _ := by rw [s.rad_full]; ring

/-- Total catalyst bits per cell per tip -/
lemma catalyst_length :
    Nat.card s.Slot * s.layout.capacity s.focus = s.Q * s.src.B := by
  rw [Layout.capacity, s.focus_hop, mul_left_comm, s.short_volume, s.Q_eq, Level.volume]
  ring

end Stage

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
