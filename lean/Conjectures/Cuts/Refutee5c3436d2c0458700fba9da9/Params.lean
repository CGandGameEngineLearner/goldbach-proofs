import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: parameters

This file fixes the data of Section 2 of Luo–Wu (arXiv:2612.38255):

* a prime `q` with `10 ^ 40 < q` (the paper needs only `10 ^ 36 < q`; the extra room
  makes every numeric side condition a one-line `omega`);
* the derived integers `p = q / 40`, `r = q % 40`, `n = 4p`, `m = q - n + 2`, `t = q + 2`,
  `h = p / 80`;
* the label alphabet `I = ZMod q`, the hubs `X = Fin 4 × ZMod p`, the letters
  `Y = ZMod q \ {10 j : j < n - 2}` (as the finset `Yset`), and `T = X ⊕ Y`;
* the endpoint sets `E i` and the incidence sets `D x`;
* the Section 4 constants `H = 10 ^ 11`, `B = 3 * 10 ^ 10`, `K = 10 ^ 10`.

No numeral larger than `10 ^ 40` is ever evaluated.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

/-! ### Circular distance on `ZMod q` -/

/-- Circular norm `‖u‖ = min ([u]_q, [-u]_q)`. -/
def cnorm {q : ℕ} (u : ZMod q) : ℕ := min u.val (-u).val

/-- Circular distance `‖u - v‖`. -/
def cdist {q : ℕ} (u v : ZMod q) : ℕ := cnorm (u - v)

theorem cnorm_neg {q : ℕ} (u : ZMod q) : cnorm (-u) = cnorm u := by
  unfold cnorm
  rw [neg_neg, min_comm]

theorem cnorm_zero {q : ℕ} : cnorm (0 : ZMod q) = 0 := by
  simp [cnorm]

theorem cnorm_le_val {q : ℕ} (u : ZMod q) : cnorm u ≤ u.val := min_le_left _ _

theorem cnorm_le_val_neg {q : ℕ} (u : ZMod q) : cnorm u ≤ (-u).val := min_le_right _ _

theorem cdist_comm {q : ℕ} (u v : ZMod q) : cdist u v = cdist v u := by
  unfold cdist
  rw [← cnorm_neg, neg_sub]

theorem cdist_self {q : ℕ} (u : ZMod q) : cdist u u = 0 := by
  simp [cdist, cnorm_zero]

/-! ### Section 4 constants -/

/-- `H = 10 ^ 11`. -/
def constH : ℕ := 10 ^ 11

/-- `B = 3 * 10 ^ 10`. -/
def constB : ℕ := 3 * 10 ^ 10

/-- `K = H / 10 = 10 ^ 10`. -/
def constK : ℕ := 10 ^ 10

theorem constH_eq : constH = 100000000000 := by norm_num [constH]

theorem constB_eq : constB = 30000000000 := by norm_num [constB]

theorem constK_eq : constK = 10000000000 := by norm_num [constK]

theorem constK_mul_ten : 10 * constK = constH := by
  rw [constK_eq, constH_eq]

/-! ### The parameter structure -/

/-- The data of the construction: a prime `q > 10 ^ 40`. -/
structure Params where
  /-- The prime `q`. -/
  q : ℕ
  /-- `q` is prime. -/
  prime : q.Prime
  /-- `q` is large. -/
  large : 10 ^ 40 < q

/-- Parameters exist: there are infinitely many primes. -/
theorem exists_params : Nonempty Params := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (10 ^ 40 + 1)
  exact ⟨⟨q, hp, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hq⟩⟩

namespace Params

variable (P : Params)

/-- `p = ⌊q / 40⌋`. -/
def p : ℕ := P.q / 40

/-- `r = q mod 40`. -/
def r : ℕ := P.q % 40

/-- `n = 4p = |X|`. -/
def n : ℕ := 4 * P.p

/-- `m = q - n + 2 = |Y|`. -/
def m : ℕ := P.q - P.n + 2

/-- `t = n + m = q + 2 = |T|`. -/
def t : ℕ := P.q + 2

/-- `h = ⌊p / 80⌋`. -/
def h : ℕ := P.p / 80

/-! #### Instances -/

instance instFactPrime : Fact P.q.Prime := ⟨P.prime⟩

instance instNeZeroQ : NeZero P.q := ⟨P.prime.ne_zero⟩

/-! #### Numeric facts -/

/-- The lower bound on `q` as a literal. -/
theorem large_lit : 10000000000000000000000000000000000000000 < P.q := by
  have h := P.large
  norm_num at h
  exact h

theorem q_eq : P.q = 40 * P.p + P.r := (Nat.div_add_mod P.q 40).symm

theorem r_lt : P.r < 40 := Nat.mod_lt _ (by norm_num)

theorem p_large_lit : 100000000000000000000000000000000000000 < P.p := by
  have h1 := P.large_lit
  have h2 := P.q_eq
  have h3 := P.r_lt
  omega

theorem p_large : 10 ^ 38 < P.p := by
  have := P.p_large_lit
  norm_num
  exact this

theorem p_pos : 0 < P.p := by
  have := P.p_large_lit
  omega

instance instNeZeroP : NeZero P.p := ⟨P.p_pos.ne'⟩

theorem h_large_lit : 1000000000000000000000000000000000000 < P.h := by
  have := P.p_large_lit
  unfold h
  omega

theorem h_large : 10 ^ 36 < P.h := by
  have := P.h_large_lit
  norm_num
  exact this

theorem eighty_h_le_p : 80 * P.h ≤ P.p := by
  unfold h
  omega

theorem p_lt_eighty_h : P.p < 80 * P.h + 80 := by
  unfold h
  omega

theorem r_lt_p : P.r < P.p := by
  have := P.r_lt
  have := P.p_large_lit
  omega

theorem p_le_q : 40 * P.p ≤ P.q := by
  have := P.q_eq
  omega

theorem q_lt_41p : P.q < 41 * P.p := by
  have := P.q_eq
  have := P.r_lt_p
  omega

theorem q_ne_two : P.q ≠ 2 := by
  have := P.large_lit
  omega

theorem q_odd : Odd P.q := P.prime.odd_of_ne_two P.q_ne_two

theorem two_ne_zero_zmod : (2 : ZMod P.q) ≠ 0 := by
  intro h2
  have h : ((2 : ℕ) : ZMod P.q) = ((0 : ℕ) : ZMod P.q) := by simpa using h2
  have := P.large_lit
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 2 < P.q), Nat.zero_mod] at h
  omega

theorem n_eq : P.n = 4 * P.p := rfl

theorem t_eq : P.t = P.q + 2 := rfl

theorem m_eq : P.m = 36 * P.p + P.r + 2 := by
  unfold m n
  have := P.q_eq
  omega

theorem n_add_m : P.n + P.m = P.t := by
  unfold t
  rw [m_eq, n_eq]
  have := P.q_eq
  omega

theorem q_eq_m_add_n : P.q = P.m + P.n - 2 := by
  rw [m_eq, n_eq]
  have := P.q_eq
  omega

theorem two_le_n : 2 ≤ P.n := by
  have := P.p_pos
  unfold n
  omega

theorem ten_n_le_q : 10 * P.n ≤ P.q := by
  unfold n
  have := P.q_eq
  omega

theorem n_lt_m : P.n < P.m := by
  rw [m_eq, n_eq]
  omega

theorem m_le_q : P.m ≤ P.q := by
  rw [m_eq]
  have := P.q_eq
  have := P.p_large_lit
  omega

theorem nine_q_le_ten_m : 9 * P.q ≤ 10 * P.m := by
  rw [m_eq]
  have := P.q_eq
  have := P.r_lt
  omega

theorem n_large : 10 ^ 38 < P.n := by
  have := P.p_large
  unfold n
  omega

/-- `H^3` is tiny compared with `q` (used for the radii in Lemma 4.2). -/
theorem constH_cube_lt : 10000 * constH ^ 3 < P.q := by
  have := P.large_lit
  rw [constH_eq]
  norm_num
  omega

theorem constB_lt_p : 1000 * constB < P.p := by
  have := P.p_large_lit
  rw [constB_eq]
  omega

/-! ### Labels, hubs and letters -/

/-- Labels `I = 𝔽_q`; they index the ordinary paths. -/
abbrev I : Type := ZMod P.q

/-- Hubs of the first kind, `X = {0,1,2,3} × ℤ_p`. -/
abbrev X : Type := Fin 4 × ZMod P.p

/-- The `n - 2` excluded letters `10 j`, `j < n - 2`. -/
def excl : Finset (ZMod P.q) :=
  (Finset.range (P.n - 2)).image fun j => ((10 * j : ℕ) : ZMod P.q)

/-- The letters `Y = 𝔽_q \ {10 j : j < n - 2}`, as a finset of `ZMod q`. -/
def Yset : Finset (ZMod P.q) := P.exclᶜ

/-- Hubs of the second kind (letters), as a type. -/
abbrev Y : Type := {y : ZMod P.q // y ∈ P.Yset}

/-- All hubs `T = X ⊔ Y`. -/
abbrev T : Type := P.X ⊕ P.Y

/-- Path indices: one ordinary path per label, plus the two special paths. -/
abbrev PathIdx : Type := ZMod P.q ⊕ Fin 2

theorem card_I : Fintype.card P.I = P.q := ZMod.card P.q

theorem card_X : Fintype.card P.X = P.n := by
  simp [X, n, ZMod.card]

theorem card_PathIdx : Fintype.card P.PathIdx = P.t := by
  simp [PathIdx, t, ZMod.card]

theorem ten_mul_lt_q {j : ℕ} (hj : j < P.n - 2) : 10 * j < P.q := by
  have := P.ten_n_le_q
  omega

theorem card_excl : P.excl.card = P.n - 2 := by
  unfold excl
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have h1 : ((10 * a : ℕ) : ZMod P.q).val = ((10 * b : ℕ) : ZMod P.q).val :=
    congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt (P.ten_mul_lt_q ha),
    ZMod.val_natCast_of_lt (P.ten_mul_lt_q hb)] at h1
  omega

theorem card_Yset : P.Yset.card = P.m := by
  unfold Yset
  rw [Finset.card_compl, ZMod.card, card_excl]
  have := P.two_le_n
  have := P.ten_n_le_q
  unfold m
  omega

theorem card_Y : Fintype.card P.Y = P.m := by
  rw [Fintype.card_coe, card_Yset]

theorem mem_excl_iff (y : ZMod P.q) :
    y ∈ P.excl ↔ y.val % 10 = 0 ∧ y.val < 10 * (P.n - 2) := by
  unfold excl
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [ZMod.val_natCast_of_lt (P.ten_mul_lt_q hj)]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨y.val / 10, by omega, ?_⟩
    have : 10 * (y.val / 10) = y.val := by omega
    rw [this, ZMod.natCast_zmod_val]

theorem mem_Yset_iff (y : ZMod P.q) :
    y ∈ P.Yset ↔ ¬ (y.val % 10 = 0 ∧ y.val < 10 * (P.n - 2)) := by
  rw [← mem_excl_iff]
  simp [Yset]

theorem mem_Yset_of_mod (y : ZMod P.q) (hy : y.val % 10 ≠ 0) : y ∈ P.Yset := by
  rw [mem_Yset_iff]
  omega

theorem mem_Yset_of_ge (y : ZMod P.q) (hy : 10 * (P.n - 2) ≤ y.val) : y ∈ P.Yset := by
  rw [mem_Yset_iff]
  omega

/-- Two disjoint four-element letter sets `B₁, B₂ ⊆ Y` for the special paths. -/
theorem exists_special_blocks :
    ∃ B₁ B₂ : Finset (ZMod P.q), B₁ ⊆ P.Yset ∧ B₂ ⊆ P.Yset ∧ Disjoint B₁ B₂ ∧
      B₁.card = 4 ∧ B₂.card = 4 := by
  have hY := P.card_Yset
  have hm := P.n_lt_m
  have hn := P.two_le_n
  have hp := P.p_large_lit
  have hn4 := P.n_eq
  obtain ⟨B₁, h1, c1⟩ := Finset.exists_subset_card_eq (s := P.Yset) (n := 4) (by omega)
  have hc : 4 ≤ (P.Yset \ B₁).card := by
    have := Finset.card_sdiff_add_card_inter P.Yset B₁
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := P.Yset) (s₂ := B₁))
    omega
  obtain ⟨B₂, h2, c2⟩ := Finset.exists_subset_card_eq hc
  refine ⟨B₁, B₂, h1, h2.trans Finset.sdiff_subset, ?_, c1, c2⟩
  exact Finset.disjoint_of_subset_right h2 Finset.disjoint_sdiff

/-! ### Endpoint data -/

/-- The layer `a` of a label: `i.val = a * p + b`. -/
def layer (i : ZMod P.q) : ℕ := i.val / P.p

/-- The remainder `b` of a label: `i.val = a * p + b`, `b < p`. -/
def rem (i : ZMod P.q) : ℕ := i.val % P.p

/-- The element of `E i` with first coordinate `j`: `(j, [b + a (h + j)]_p)`. -/
def epoint (i : ZMod P.q) (j : Fin 4) : P.X :=
  (j, ((P.rem i + P.layer i * (P.h + j.val) : ℕ) : ZMod P.p))

/-- `E i = {(j, [b + a (h + j)]_p) : j ≤ 3}`. -/
def E (i : ZMod P.q) : Finset P.X := Finset.univ.image (P.epoint i)

/-- `D x = {i : x ∈ E i}`. -/
def D (x : P.X) : Finset (ZMod P.q) := Finset.univ.filter fun i => x ∈ P.E i

/-- `d x = |D x|`, the degree of the hub `x`. -/
def d (x : P.X) : ℕ := (P.D x).card

/-- `D(Z) = ⋃_{x ∈ Z} D x`. -/
def DZ (Z : Finset P.X) : Finset (ZMod P.q) := Z.biUnion P.D

theorem val_eq (i : ZMod P.q) : i.val = P.p * P.layer i + P.rem i :=
  (Nat.div_add_mod _ _).symm

theorem rem_lt (i : ZMod P.q) : P.rem i < P.p := Nat.mod_lt _ P.p_pos

theorem layer_le (i : ZMod P.q) : P.layer i ≤ 40 := by
  have h1 : i.val < 41 * P.p := lt_trans (ZMod.val_lt i) P.q_lt_41p
  have h2 : P.layer i < 41 := (Nat.div_lt_iff_lt_mul P.p_pos).2 (by linarith)
  omega

theorem rem_lt_r_of_layer (i : ZMod P.q) (h40 : P.layer i = 40) : P.rem i < P.r := by
  have h1 := P.val_eq i
  have h2 := ZMod.val_lt i
  have h3 := P.q_eq
  rw [h40] at h1
  omega

theorem epoint_fst (i : ZMod P.q) (j : Fin 4) : (P.epoint i j).1 = j := rfl

theorem epoint_injective (i : ZMod P.q) : Function.Injective (P.epoint i) :=
  fun _ _ hab => congrArg Prod.fst hab

theorem card_E (i : ZMod P.q) : (P.E i).card = 4 := by
  rw [E, Finset.card_image_of_injective _ (P.epoint_injective i)]
  simp

theorem epoint_mem_E (i : ZMod P.q) (j : Fin 4) : P.epoint i j ∈ P.E i :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

theorem mem_E_iff {i : ZMod P.q} {x : P.X} : x ∈ P.E i ↔ P.epoint i x.1 = x := by
  constructor
  · intro hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx
    have : j = x.1 := by rw [← hj]; rfl
    rw [← this]
    exact hj
  · intro hx
    rw [← hx]
    exact P.epoint_mem_E i x.1

theorem mem_D {x : P.X} {i : ZMod P.q} : i ∈ P.D x ↔ x ∈ P.E i := by
  simp [D]

theorem mem_D_iff {x : P.X} {i : ZMod P.q} :
    i ∈ P.D x ↔ ((P.rem i + P.layer i * (P.h + x.1.val) : ℕ) : ZMod P.p) = x.2 := by
  rw [mem_D, mem_E_iff]
  constructor
  · intro hx
    exact congrArg Prod.snd hx
  · intro hx
    exact Prod.ext rfl hx

theorem epoint_mem_D (i : ZMod P.q) (j : Fin 4) : i ∈ P.D (P.epoint i j) :=
  P.mem_D.2 (P.epoint_mem_E i j)

theorem mem_DZ {Z : Finset P.X} {i : ZMod P.q} : i ∈ P.DZ Z ↔ ∃ x ∈ Z, i ∈ P.D x := by
  simp [DZ]

theorem DZ_empty : P.DZ ∅ = ∅ := by
  simp [DZ]

theorem D_subset_DZ {Z : Finset P.X} {x : P.X} (hx : x ∈ Z) : P.D x ⊆ P.DZ Z :=
  Finset.subset_biUnion_of_mem P.D hx

theorem DZ_mono {Z Z' : Finset P.X} (h : Z ⊆ Z') : P.DZ Z ⊆ P.DZ Z' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

end Params

end Conjectures.Mathoverflow.KriesellDegreeTwo
