import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z23SquareSample

section PartClock
noncomputable section
namespace Shape
open Quarter Filter
open scoped Classical Topology

def dust : ℝ := (10^29:ℝ)⁻¹
def chip : ℝ := (10^22:ℝ)⁻¹
def rho : ℝ := (10^11:ℝ)⁻¹
def fat : ℝ := (10^9:ℝ)⁻¹
def quiet (K : ℕ) := (base K)^dust
def gate (K : ℕ) := (base K)^rho
def tick (K : ℕ) := ⌊blockL K⌋₊-1
def age (K j : ℕ) := j * tick K
def top (m : ℕ) := (1+dust)*(m:ℝ)
def wall (K j : ℕ) := (j:ℝ)*(blockL K + 4)
def ledge (K j : ℕ) := (j:ℝ)*blockL K

lemma dust_pos : 0 < dust := by norm_num [dust]
lemma chip_pos : 0 < chip := by norm_num [chip]
lemma rho_pos : 0 < rho := by norm_num [rho]
lemma fat_pos : 0 < fat := by norm_num [fat]
lemma top_add (m n : ℕ) : top (m+n) = top m + top n := by unfold top;push_cast;ring
lemma top_ge (m : ℕ) : (m:ℝ) ≤ top m := le_mul_of_one_le_left (by positivity)
  (le_add_of_nonneg_right dust_pos.le)
lemma ledge_add (K m n : ℕ) : ledge K (m+n) = ledge K m + ledge K n := by
  unfold ledge;push_cast;ring
lemma wall_add (K m n : ℕ) : wall K (m+n) = wall K m + wall K n := by
  unfold wall;push_cast;ring
lemma age_add (K m n : ℕ) : age K (m+n) = age K m + age K n := Nat.add_mul ..
lemma wall_eq (K j : ℕ) : wall K j = ledge K j + ↑(16*j:ℕ)/4 := by
  unfold wall ledge;push_cast;ring
lemma ledge_le_wall (K j : ℕ) : ledge K j ≤ wall K j := by rw [wall_eq];exact le_add_of_nonneg_right (by positivity)

variable {K k j : ℕ} {ω : Pick K}

structure Scale (K : ℕ) : Prop where
  size : 10^35 ≤ blockL K
  qbig : 200*blockL K ≤ quiet K
  pay : tax ≤ quiet K
  fee : fare ≤ quiet K
  shape : 4*normal ≤ quiet K

structure Stage (k : ℕ) (ω : Pick K) : Prop extends Chosen k (quiet K) (gate K) ω, Scale K

lemma head_event : Tendsto blockL atTop atTop :=
  Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))

lemma scale_event : ∀ᶠ K : ℕ in atTop, Scale K := by
  have hN : Tendsto base atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hv : Tendsto quiet atTop atTop := (tendsto_rpow_atTop dust_pos).comp hN
  filter_upwards [head_event.eventually (eventually_ge_atTop (10^35)),
    head_event.eventually (eventually_ge_atTop (400/dust^2)),
    hv.eventually (eventually_ge_atTop tax),hv.eventually (eventually_ge_atTop fare),
    hv.eventually (eventually_ge_atTop (4*normal)),hN.eventually (eventually_gt_atTop 0)]
    with K hL hq ht hf hw hn
  refine ⟨hL,?_,ht,hf,hw⟩
  rw [quiet,Real.rpow_def_of_pos hn]
  have hd := dust_pos
  have hh : 0 < blockL K := by linarith
  change _ ≤ Real.exp (blockL K * dust)
  apply le_trans _ (Real.pow_div_factorial_le_exp _ (by positivity) 2)
  rw [div_le_iff₀ (by positivity)] at hq
  norm_num [Nat.factorial]
  nlinarith only [mul_le_mul_of_nonneg_left hq hh.le]

theorem stage_event (hRH : RiemannHypothesis) (k : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∃ ω : Pick K, Stage k ω := by
  filter_upwards [eventually_chosen hRH k dust_pos rho_pos (by norm_num [rho]),scale_event]
    with K h hs
  obtain ⟨ω,h⟩ := h
  exact ⟨ω,h,hs⟩

namespace Scale
lemma Lpos (h : Scale K) : 0 < blockL K := by linarith [h.size]
lemma qhuge (h : Scale K) : 200000 ≤ quiet K := by linarith [h.size,h.qbig]
lemma qone (h : Scale K) : 1 ≤ quiet K := by linarith [h.qhuge]
lemma qpos (h : Scale K) : 0 < quiet K := by linarith [h.qone]
lemma ghuge (h : Scale K) : 200000 ≤ gate K := by
  apply h.qhuge.trans
  have hb : 1 ≤ base K := by
    by_contra! hn
    exact (not_lt.mpr (Real.log_nonpos (by positivity) hn.le)) h.Lpos
  exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num [dust,rho])
lemma bounds (h : Scale K) :
    (tick K:ℝ)+1 ≤ blockL K ∧ blockL K ≤ (tick K:ℝ)+2 := by
  have hn : 1 ≤ ⌊blockL K⌋₊ := Nat.le_floor (by push_cast;linarith [h.size])
  rw [tick,Nat.cast_sub hn,Nat.cast_one]
  constructor <;> linarith [Nat.floor_le h.Lpos.le,Nat.lt_floor_add_one (blockL K)]
lemma huge (h : Scale K) : 10^34 ≤ (tick K:ℝ) := by linarith [h.size,h.bounds.2]
lemma pos (h : Scale K) : 0 < tick K := by exact_mod_cast (by linarith [h.huge] : (0:ℝ) < tick K)

lemma room (h : Scale K) (j : ℕ) :
    (age K j:ℝ)+j ≤ ledge K j ∧ wall K j + 2*j ≤ top (age K j) := by
  unfold age ledge wall top
  rw [Nat.cast_mul]
  have hx : blockL K + 6 ≤ (1+dust)*tick K := by
    unfold dust; linarith [h.huge,h.bounds.2]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h.bounds.1 (Nat.cast_nonneg (α:=ℝ) j)]
  · nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) j)]

lemma range (h : Scale K) (hj : 1 ≤ j) :
    2 ≤ ledge K j ∧ (age K j:ℝ)+1 ≤ ledge K j ∧ wall K j + 1 ≤ top (age K j) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have ha := h.room j
  exact ⟨le_trans (by linarith [h.size] : 2 ≤ blockL K)
    (le_mul_of_one_le_left h.Lpos.le hj'),by linarith [ha.1],by linarith [ha.2]⟩

lemma age_huge (h : Scale K) (hj : 1 ≤ j) : 10^34 ≤ (age K j:ℝ) := by
  rw [age,Nat.cast_mul]; exact h.huge.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hj))
lemma ledge_hi (h : Scale K) (j : ℕ) : ledge K j ≤ top (age K j) :=
  (ledge_le_wall ..).trans ((le_add_of_nonneg_right (by positivity)).trans (h.room j).2)
end Scale
end Shape
end
end PartClock
