import Mathlib

/- Improving the unrestricted second-layer lower bound for MAX.
The diagonal comparison follows the opposite-input argument in
JayPiZimmermann/Max_Caterpillar (f46e7c73ff56588649416d1edb09b60d10799fc4),
research/sN/frontierN/overnight_general_antipodal.md.
The saturation obstruction uses a new five-pair identity. -/

open Finset Filter Module
open scoped Topology

noncomputable section
namespace MaxSaturation

abbrev Five := Fin 5
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := Vec n →ₗ[ℝ] ℝ

def pos (a : ℝ) := max 0 a

/-- A positive response needs only red winners, a negative one only blue. -/
def Mark (A S : Finset Five) (x : ℝ) :=
  (0 < x → S ⊆ A) ∧ (x < 0 → S ⊆ Aᶜ)

lemma Mark.zero {A S : Finset Five} {x : ℝ} (m : Mark A S x)
    {i j : Five} (hi : i ∈ S) (hj : j ∈ S) (r : i ∈ A) (b : j ∉ A) : x = 0 := by
  rcases lt_trichotomy 0 x with h | h | h
  · exact (b (m.1 h hj)).elim
  · exact h.symm
  · exact (mem_compl.mp (m.2 h hi) r).elim

lemma Mark.blue {A S : Finset Five} {x : ℝ} (m : Mark A S x)
    (small : A.card ≤ 1) (big : 1 < S.card) : pos x = 0 := by
  exact max_eq_left (le_of_not_gt fun h => big.not_ge ((card_le_card (m.1 h)).trans small))

lemma Mark.red {A S : Finset Five} {x : ℝ} (m : Mark A S x)
    (small : Aᶜ.card ≤ 1) (big : 1 < S.card) : pos x = x := by
  exact max_eq_right (le_of_not_gt fun h => big.not_ge ((card_le_card (m.2 h)).trans small))

/-- A linear form vanishing on every mixed pair and on the full set
is zero. The two nonempty colour classes have unequal size. -/
lemma mixed_zero (A : Finset Five) (u : Five → ℝ)
    (red : 1 < A.card) (blue : 1 < Aᶜ.card)
    (h : ∀ i ∈ A, ∀ j ∉ A, u i + u j = 0) (hz : ∑ i, u i = 0) :
    ∀ i, u i = 0 := by
  obtain ⟨r, hr, _⟩ := exists_mem_ne red 0
  obtain ⟨b, hb, _⟩ := exists_mem_ne blue 0
  have hbr := h r hr b (mem_compl.mp hb)
  have a (i) (hi : i ∈ A) : u i = u r := by linarith [h i hi b (mem_compl.mp hb)]
  have c (i) (hi : i ∈ Aᶜ) : u i = -u r := by linarith [h r hr i (mem_compl.mp hi)]
  rw [← sum_add_sum_compl A, sum_congr rfl a, sum_congr rfl c, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hz
  have diff : (A.card : ℝ) - Aᶜ.card ≠ 0 := sub_ne_zero.mpr (by
    norm_cast
    have htot : A.card + Aᶜ.card = 5 := (card_add_card_compl A).trans (Fintype.card_fin _)
    omega)
  have z : u r = 0 := (mul_eq_zero.mp (show ((A.card : ℝ) - Aᶜ.card) * u r = 0 by
    linarith)).resolve_left diff
  intro i
  by_cases hi : i ∈ A
  · exact (a i hi).trans z
  · rw [c i (mem_compl.mpr hi), z, neg_zero]

def pairTotal (p : Five → Five → ℝ) : ℝ :=
  ∑ i : Five, ∑ j ∈ univ.erase i, p i j

lemma total_of_differences (p : Five → Five → ℝ) (c : Five → ℝ)
    (h : ∀ i j, i ≠ j → p i j = c i + c j) :
    pairTotal p = 8 * ∑ i, c i := by
  have side (i : Five) : ∑ j ∈ univ.erase i, p i j = 3*c i + ∑ j, c j := by
    rw [sum_congr rfl (fun j hj => h i j (mem_erase.mp hj).1.symm),
        sum_add_distrib, sum_erase_eq_sub (mem_univ i), sum_const, nsmul_eq_mul]
    norm_num [Five]
    ring
  unfold pairTotal
  rw [sum_congr rfl (fun i _ => side i), sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  norm_num [Five]
  ring


/-- Rectification preserves the ordered-pair identity under the colour restriction. -/
lemma rectify (A : Finset Five) (p m : Five → Five → ℝ) (a b : ℝ)
    (c : Five → ℝ) (hp : ∀ i j, i ≠ j → Mark A {i,j} (p i j))
    (hm : ∀ i j, i ≠ j → Mark A {i,j}ᶜ (m i j))
    (ha : Mark A univ a) (hb : Mark A univ b)
    (h : ∀ i j, i ≠ j → p i j - m i j = c i + c j)
    (ht : a - b = ∑ i, c i) :
    pairTotal (fun i j => pos (p i j) - pos (m i j)) = 8 * (pos a - pos b) := by
  have big (i j : Five) (e : i ≠ j) : 1 < ({i,j} : Finset Five).card ∧
      1 < ({i,j}ᶜ : Finset Five).card := by
    rw [card_compl, card_pair e]
    decide
  have full : 1 < (univ : Finset Five).card := by simp [Five]
  rcases le_or_gt A.card 1 with small | red
  · rw [ha.blue small full, hb.blue small full, sub_self, mul_zero]
    exact sum_eq_zero fun i _ => sum_eq_zero fun j hj => by
      have e := (mem_erase.mp hj).1.symm
      dsimp only
      rw [(hp i j e).blue small (big i j e).1, (hm i j e).blue small (big i j e).2, sub_self]
  rcases le_or_gt Aᶜ.card 1 with small | blue
  · rw [ha.red small full, hb.red small full, ht]
    refine total_of_differences _ _ fun i j e => ?_
    rw [(hp i j e).red small (big i j e).1, (hm i j e).red small (big i j e).2, h i j e]
  obtain ⟨r, hr, _⟩ := exists_mem_ne red 0
  obtain ⟨s, hs, _⟩ := exists_mem_ne blue 0
  have az := ha.zero (mem_univ r) (mem_univ s) hr (mem_compl.mp hs)
  have bz := hb.zero (mem_univ r) (mem_univ s) hr (mem_compl.mp hs)
  have cz : ∀ i, c i = 0 := by
    refine mixed_zero A c red blue ?_ (by rw [← ht, az, bz, sub_self])
    intro i hi j hj
    have e : i ≠ j := ne_of_mem_of_not_mem hi hj
    obtain ⟨u,hu,eu⟩ := exists_mem_ne red i
    obtain ⟨v,hv,ev⟩ := exists_mem_ne blue j
    have hu' : u ∈ ({i,j}ᶜ : Finset Five) := by
      simp [eu, ne_of_mem_of_not_mem hu hj]
    have hv' : v ∈ ({i,j}ᶜ : Finset Five) := by
      simp [ev, (ne_of_mem_of_not_mem hi (mem_compl.mp hv)).symm]
    rw [← h i j e, (hp i j e).zero (by simp : i ∈ ({i,j} : Finset Five))
        (by simp : j ∈ ({i,j} : Finset Five)) hi hj,
      (hm i j e).zero hu' hv' hu (mem_compl.mp hv), sub_self]
  rw [az, bz, sub_self, mul_zero]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
  have eq := h i j (mem_erase.mp hj).1.symm
  rw [cz, cz, add_zero, sub_eq_zero] at eq
  dsimp only
  rw [eq, sub_self]


variable {n : ℕ}

/-- The odd part of each local directional difference is linear.
The scale may depend on the direction. -/
structure Regular (g : Vec n → ℝ) : Prop where
  cont : Continuous g
  diff : ∀ z, ∃ D : Form n, ∀ u, ∀ᶠ t : ℝ in 𝓝[>] 0,
    g (z + t • u) - g (z - t • u) = t * D u

def diffAt (z u : Vec n) (t : ℝ) : (Vec n → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (z + t • u) : (Vec n → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (z - t • u)

def assess (u : Five → Vec n) (t : ℝ) : (Vec n → ℝ) →ₗ[ℝ] ℝ :=
  let z := ∑ i, u i
  (∑ i : Five, ∑ j ∈ univ.erase i, diffAt z (u i + u j) t) -
    (8 : ℝ) • diffAt z z t

lemma assess_apply (u : Five → Vec n) (t : ℝ) (f : Vec n → ℝ) (z : Vec n)
    (hz : z = ∑ i, u i) :
    assess u t f =
    pairTotal (fun i j => f (z + t • (u i + u j)) - f (z - t • (u i + u j))) -
    8 * (f (z + t • z) - f (z - t • z)) := by
  simp only [assess, diffAt, hz, pairTotal, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul]

def MarkedAt (A : Finset Five) (u : Five → Vec n) (t : ℝ) (g : Vec n → ℝ) :=
  let z := ∑ i, u i
  (∀ i j, i ≠ j → Mark A {i,j} (g (z + t • (u i + u j)))) ∧
  (∀ i j, i ≠ j → Mark A {i,j}ᶜ (g (z - t • (u i + u j)))) ∧
  Mark A univ (g (z + t • z)) ∧ Mark A univ (g (z - t • z))

lemma Regular.probes {g : Vec n → ℝ} (hg : Regular g) (u : Five → Vec n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, assess u t g = 0 ∧
      ∀ A, MarkedAt A u t g → assess u t (pos ∘ g) = 0 := by
  let z := ∑ i, u i
  obtain ⟨D, hD⟩ := hg.diff z
  have pairs : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j,
      g (z + t • (u i + u j)) - g (z - t • (u i + u j)) = t * D (u i + u j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hD _
  filter_upwards [pairs, hD z] with t h hz
  let c (i) := t * D (u i)
  have allc : g (z + t • z) - g (z - t • z) = ∑ i, c i := by
    rw [hz]
    simp only [z, c, map_sum, mul_sum]
  have pairc (i j) (_ : i ≠ j) :
      g (z + t • (u i + u j)) - g (z - t • (u i + u j)) = c i + c j := by
    rw [h, map_add, mul_add]
  constructor
  · rw [assess_apply u t g z rfl, total_of_differences _ c pairc, allc, sub_self]
  · intro A H
    rw [assess_apply u t _ z rfl, sub_eq_zero]
    exact rectify A _ _ _ _ c H.1 H.2.1 H.2.2.1 H.2.2.2 pairc allc


variable [NeZero n]

def peak (x : Vec n) : ℝ := univ.sup' univ_nonempty x

lemma peak_ge (x : Vec n) (i : Fin n) : x i ≤ peak x := le_sup' x (mem_univ i)

lemma peak_eq {x : Vec n} {i : Fin n} (hi : ∀ l, x l ≤ x i) : peak x = x i :=
  le_antisymm (sup'_le _ _ fun l _ => hi l) (peak_ge x i)

lemma peak_at (x : Vec n) : ∃ i, peak x = x i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty x
  exact ⟨i,h⟩

def oddPeak (x : Vec n) : ℝ := peak x - peak (-x)

/-- It suffices to have an upper bound for the odd difference.
The exact rectified formula is needed only on the common kernel. -/
structure Envelope (n q : ℕ) [NeZero n] where
  J : Finset (Fin q)
  card : J.card + 2 ≤ q
  L : Form n
  b : Fin q → Form n
  v : Fin q → ℝ
  G : Fin q → Vec n → ℝ
  P : Vec n → ℝ
  base : Regular P
  rows : ∀ j ∈ J, Regular (G j)
  upper : ∀ x, oddPeak x ≤ L x + ∑ j ∈ J,
    v j * (pos (G j x) - pos (G j x - b j x))
  onZero : ∀ x, L x = 0 → (∀ j ∈ J, b j x = 0) →
    peak x = P x + ∑ j ∈ J, v j * pos (G j x)

variable {q : ℕ}

namespace Envelope

variable (E : Envelope n q)

def tests : Vec n →ₗ[ℝ] ℝ × (↥E.J → ℝ) :=
  E.L.prod (LinearMap.pi fun j : E.J => E.b j)

abbrev V := E.tests.ker

lemma vanish (x : Vec n) : x ∈ E.V ↔ E.L x = 0 ∧ ∀ j ∈ E.J, E.b j x = 0 := by
  change (E.L x, fun j : E.J => E.b j x) = (0,0) ↔ _
  simp only [Prod.mk.injEq, funext_iff, Pi.zero_apply, Subtype.forall]

lemma balanced {x : Vec n} (hx : x ∈ E.V) : peak x = peak (-x) := by
  have h (y : Vec n) (hy : y ∈ E.V) : peak y ≤ peak (-y) := by
    obtain ⟨hL,hb⟩ := (E.vanish _).mp hy
    have sum : (∑ j ∈ E.J, E.v j * (pos (E.G j y) - pos (E.G j y - E.b j y))) = 0 :=
      sum_eq_zero fun j hj => by rw [hb j hj, sub_zero, sub_self, mul_zero]
    have q := E.upper y
    rwa [sum, hL, add_zero, oddPeak, sub_nonpos] at q
  exact le_antisymm (h x hx) (by simpa using h (-x) (E.V.neg_mem hx))

end Envelope

/-- An exposed opposite coordinate pair. A direction in V breaks
every minimum tie at the negative partner without affecting tests. -/
structure Spike (V : Submodule ℝ (Vec n)) where
  hi : Fin n
  lo : Fin n
  u : Vec n
  mem : u ∈ V
  top : u hi = 1
  bot : u lo = -1
  rest : ∀ k, k ≠ lo → 0 ≤ u k
  opp : ∀ x ∈ V, x hi = -x lo

namespace Spike

variable {V : Submodule ℝ (Vec n)} (s : Spike V)

def Wins (x : Vec n) := x ∈ V ∧ ∀ k, x s.lo ≤ x k

lemma tilt (y : Vec n) : ∃ z : Vec n, z - y ∈ V ∧
    ∀ k, z s.lo ≤ z k := by
  let c := peak y + peak (-y) + 1
  refine ⟨y + c • s.u, by simpa using V.smul_mem c s.mem, ?_⟩
  intro k
  by_cases eq : k = s.lo
  · rw [eq]
  have h := peak_ge y s.lo
  have h' := peak_ge (-y) k
  rw [Pi.neg_apply] at h'
  have posc : 0 ≤ c := by dsimp [c]; linarith [peak_ge y k]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s.bot]
  have hp := mul_nonneg posc (s.rest k eq)
  dsimp [c] at *
  linarith

lemma support {x : Vec n} (hx : s.Wins x) {t : ℝ} (ht : 0 < t)
    {z : Vec n} (hz : ∀ k, z s.lo ≤ z k) :
    t * (z s.hi + z s.lo) ≤ oddPeak (x + t • z) := by
  have h : peak (-(x + t • z)) = -(x + t • z) s.lo := by
    apply peak_eq (i := s.lo)
    intro k
    simp only [Pi.neg_apply, neg_le_neg_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (hx.2 k) (mul_le_mul_of_nonneg_left (hz k) ht.le)
  rw [oddPeak, h]
  have a := peak_ge (x + t • z) s.hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s.opp x hx.1] at a ⊢
  linarith

end Spike


namespace Envelope

variable (E : Envelope n q)

lemma side (s : Spike E.V) {x : Vec n} (hx : s.Wins x)
    (j : Fin q) (hj : j ∈ E.J) (nz : E.G j x ≠ 0)
    (y : Vec n) (others : ∀ k ∈ E.J, k ≠ j → E.b k y = 0) :
    y s.hi + y s.lo ≤ E.L y + (if 0 < E.G j x then E.v j * E.b j y else 0) := by
  obtain ⟨z,hz,least⟩ := s.tilt y
  obtain ⟨a,b⟩ := (E.vanish _).mp hz
  have pair := s.opp _ hz
  rw [Pi.sub_apply, Pi.sub_apply] at pair
  rw [map_sub, sub_eq_zero] at a
  have b' (k) (hk : k ∈ E.J) : E.b k z = E.b k y := sub_eq_zero.mp (by
    rw [← map_sub]; exact b k hk)
  obtain ⟨X,B⟩ := (E.vanish x).mp hx.1
  have lim : Tendsto (fun t : ℝ => x + t • z) (𝓝[>] 0) (𝓝 x) := by
    have hh : Continuous (fun t : ℝ => x + t • z) := by fun_prop
    simpa using hh.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  have hG := ((E.rows j hj).cont.tendsto x).comp lim
  have lin := ((E.b j).continuous_of_finiteDimensional.tendsto x).comp lim
  have hB := hG.sub lin
  rw [B j hj, sub_zero] at hB
  have close : ∀ᶠ t : ℝ in 𝓝[>] 0,
      pos (E.G j (x + t • z)) - pos (E.G j (x + t • z) - E.b j (x + t • z)) =
      if 0 < E.G j x then E.b j (x + t • z) else 0 := by
    rcases lt_or_gt_of_ne nz with neg | h
    · filter_upwards [hG.eventually (eventually_lt_nhds neg),
        hB.eventually (eventually_lt_nhds neg)] with t h₁ h₂
      dsimp only [Function.comp_apply] at h₁ h₂
      simp only [pos, ite_eq_right neg.not_gt, max_eq_left h₁.le, max_eq_left h₂.le, sub_self]
    · filter_upwards [hG.eventually (lt_mem_nhds h),
        hB.eventually (lt_mem_nhds h)] with t h₁ h₂
      dsimp only [Function.comp_apply] at h₁ h₂
      simp only [pos, ite_eq_left h, max_eq_right h₁.le, max_eq_right h₂.le, sub_sub_cancel]
  have epos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hg⟩ := (epos.and close).exists
  have pt : 0 < t := ht
  have bound := (s.support hx pt least).trans (E.upper (x + t • z))
  rw [sum_eq_single_of_mem j hj] at bound
  · rw [hg, map_add, X, map_smul, a, zero_add] at bound
    apply le_of_mul_le_mul_left _ pt
    split <;> rename_i h
    · rw [ite_eq_left h, map_add, B j hj, map_smul, b' j hj, zero_add] at bound
      simp only [smul_eq_mul] at bound
      nlinarith [congrArg (t * ·) pair]
    · rw [ite_eq_right h, mul_zero, add_zero] at bound
      simp only [smul_eq_mul] at bound
      nlinarith [congrArg (t * ·) pair]
  · intro k hk ne
    rw [map_add, B k hk, map_smul, b' k hk, others k hk ne, smul_zero, add_zero, sub_zero,
      sub_self, mul_zero]

lemma mark (u : Five → Spike E.V) (surj : Function.Surjective E.tests)
    (j : Fin q) (hj : j ∈ E.J) (v : E.v j ≠ 0) :
    ∃ A : Finset Five, ∀ x : Vec n, ∀ S : Finset Five,
      (∀ i ∈ S, (u i).Wins x) → Mark A S (E.G j x) := by
  classical
  obtain ⟨y, hy⟩ := surj (0, fun k : E.J => if k.val = j then 1 else 0)
  have byj (k) (hk : k ∈ E.J) : E.b k y = if k = j then 1 else 0 :=
    congrArg (fun t => t.2 ⟨k,hk⟩) hy
  have eq : E.b j y = 1 := by rw [byj j hj, ite_eq_left rfl]
  have other (k) (hk : k ∈ E.J) (ne : k ≠ j) : E.b k y = 0 := by rw [byj k hk, ite_eq_right ne]
  let val (i : Five) := y (u i).hi + y (u i).lo - E.L y
  refine ⟨univ.filter (fun i => val i = E.v j), ?_⟩
  intro x S hs
  have value (i) (hi : i ∈ S) (ne : E.G j x ≠ 0) :
      val i = if 0 < E.G j x then E.v j else 0 := by
    have h₁ := E.side (u i) (hs i hi) j hj ne y other
    have h₂ := E.side (u i) (hs i hi) j hj ne (-y)
      (by intro k hk nek; rw [map_neg, other k hk nek, neg_zero])
    simp only [map_neg, Pi.neg_apply, eq, mul_one, mul_neg] at h₁ h₂
    dsimp [val]
    split <;> rename_i h <;> simp only [h, ite_true, ite_false] at h₁ h₂ <;> linarith
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ _, (value i hi h.ne').trans (ite_eq_left h)⟩
  · intro h i hi
    refine mem_compl.mpr fun e => v ?_
    exact (mem_filter.mp e).2.symm.trans ((value i hi h.ne).trans (ite_eq_right h.not_gt))

end Envelope


/-- Five independently variable pairs. Only the negative coordinates
have to be exposed by a strict extremum. -/
structure Frame (V : Submodule ℝ (Vec n)) where
  s : Five → Spike V
  clean : ∀ i j, i ≠ j → (s i).u (s j).lo = 0

namespace Frame
omit [NeZero n]

variable {V : Submodule ℝ (Vec n)} (F : Frame V)

abbrev u (i) := (F.s i).u
abbrev z := ∑ i, F.u i

def comb (a : Five → ℝ) := ∑ i, a i • F.u i

lemma comb_mem (a : Five → ℝ) : F.comb a ∈ V :=
  V.sum_mem fun i _ => V.smul_mem _ (F.s i).mem

lemma comb_lo (a : Five → ℝ) (j) : F.comb a (F.s j).lo = -a j := by
  unfold comb
  simp only [Vec, Finset.sum_apply]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [u, (F.s j).bot]
  · intro i _ e
    simp [u, F.clean i j e]

lemma wins (a : Five → ℝ) (i : Five) (h : ∀ j, 0 ≤ a j ∧ a j ≤ a i) :
    (F.s i).Wins (F.comb a) := by
  refine ⟨F.comb_mem a, ?_⟩
  intro k
  rw [F.comb_lo]
  by_cases ex : ∃ j, k = (F.s j).lo
  · obtain ⟨j,rfl⟩ := ex
    rw [F.comb_lo]
    exact neg_le_neg (h j).2
  · refine (neg_nonpos.mpr (h i).1).trans ?_
    unfold comb
    simp only [Vec, Finset.sum_apply]
    exact sum_nonneg fun j _ => mul_nonneg (h j).1 ((F.s j).rest k (fun e => ex ⟨j,e⟩))

lemma full (c : ℝ) (hc : 0 ≤ 1+c) (i : Five) :
    (F.s i).Wins (F.z + c • F.z) ∧ (F.z + c • F.z) (F.s i).lo = -(1+c) := by
  have e : F.z + c • F.z = F.comb (fun _ => 1+c) := by
    unfold comb z
    rw [← Finset.smul_sum, add_smul, one_smul]
  rw [e]
  exact ⟨F.wins _ i (fun _ => ⟨hc,le_rfl⟩), F.comb_lo _ _⟩

lemma chart (i j : Five) (t : ℝ) :
    F.z + t • (F.u i + F.u j) =
    F.comb (fun r => 1 + (if r = i then t else 0) + (if r = j then t else 0)) := by
  simp only [comb, z, add_smul, one_smul, ite_smul, zero_smul, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true, smul_add]
  abel

lemma up (i j : Five) (ne : i ≠ j) (t : ℝ) (ht : 0 < t)
    (k) (hk : k ∈ ({i,j} : Finset Five)) :
    (F.s k).Wins (F.z + t • (F.u i + F.u j)) ∧
      (F.z + t • (F.u i + F.u j)) (F.s k).lo = -(1+t) := by
  rw [F.chart]
  have h : 1 + (if k = i then t else 0) + (if k = j then t else 0) = 1 + t := by
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [ne,ne.symm]
  refine ⟨F.wins _ k ?_, by rw [F.comb_lo, h]⟩
  intro r
  rw [h]
  split_ifs <;> first | subst_vars; contradiction | constructor <;> linarith

lemma down (i j : Five) (ne : i ≠ j) (t : ℝ) (ht : 0 < t) (h1 : t < 1)
    (k) (hk : k ∈ ({i,j}ᶜ : Finset Five)) :
    (F.s k).Wins (F.z - t • (F.u i + F.u j)) ∧
      (F.z - t • (F.u i + F.u j)) (F.s k).lo = -1 := by
  rw [sub_eq_add_neg, ← neg_smul, F.chart]
  have h : 1 + (if k = i then -t else 0) + (if k = j then -t else 0) = 1 := by
    have e := mem_compl.mp hk
    simp only [mem_insert, mem_singleton, not_or] at e
    simp [e]
  refine ⟨F.wins _ k ?_, by rw [F.comb_lo, h]⟩
  intro r
  rw [h]
  split_ifs <;> first | subst_vars; contradiction | constructor <;> linarith

lemma asMarks (g : Vec n → ℝ) (A : Finset Five)
    (H : ∀ x S, (∀ i ∈ S, (F.s i).Wins x) → Mark A S (g x)) (t : ℝ) (ht : 0 < t) (h1 : t < 1) :
    MarkedAt A F.u t g := by
  refine ⟨fun i j e => H _ _ (fun k hk => (F.up i j e t ht k hk).1),
    fun i j e => H _ _ (fun k hk => (F.down i j e t ht h1 k hk).1),
    H _ _ (fun k _ => (F.full t (by linarith) k).1), ?_⟩
  apply H
  intro k _
  rw [sub_eq_add_neg, ← neg_smul]
  exact (F.full (-t) (by linarith) k).1

end Frame


namespace Envelope

variable (E : Envelope n q)

def output : Vec n → ℝ := E.P + ∑ j ∈ E.J, E.v j • (pos ∘ E.G j)

lemma winner (s : Spike E.V) {x : Vec n} (hx : s.Wins x) :
    E.output x = -x s.lo := by
  obtain ⟨hL,hb⟩ := (E.vanish x).mp hx.1
  have h : peak (-x) = (-x) s.lo := peak_eq fun k => neg_le_neg (hx.2 k)
  rw [← Pi.neg_apply, ← h, ← E.balanced hx.1, E.onZero _ hL hb]
  simp only [output, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]

lemma obstruction (F : Frame E.V) (htest : Function.Surjective E.tests) : False := by
  have rows : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ E.J, ∀ A, MarkedAt A F.u t (E.G j) →
      assess F.u t (pos ∘ E.G j) = 0 :=
    (eventually_all_finset _).mpr fun j hj => ((E.rows j hj).probes F.u).mono fun _ h => h.2
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have plus : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h1,hp,hg⟩ := (plus.and (small.and ((E.base.probes F.u).and rows))).exists
  have good : assess F.u t E.output = 0 := by
    rw [output, map_add, hp.1, zero_add, map_sum]
    refine sum_eq_zero fun j hj => ?_
    by_cases hv : E.v j = 0
    · rw [hv, zero_smul, map_zero]
    obtain ⟨A, H⟩ := E.mark F.s htest j hj hv
    rw [map_smul, hg j hj A (F.asMarks _ A H t ht h1), smul_zero]
  have pair (i j) (e : i ≠ j) :
      E.output (F.z + t • (F.u i + F.u j)) - E.output (F.z - t • (F.u i + F.u j)) = t := by
    have lt : ({i,j} : Finset Five).card < (univ : Finset Five).card := by
      rw [card_pair e]; decide
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨p,h⟩ := F.up i j e t ht i (mem_insert_self _ _)
    obtain ⟨m,h'⟩ := F.down i j e t ht h1 k (mem_compl.mpr hk)
    rw [E.winner _ p, E.winner _ m, h, h']
    ring
  have sum : pairTotal (fun i j => E.output (F.z + t • (F.u i + F.u j)) -
      E.output (F.z - t • (F.u i + F.u j))) = 20*t := by
    rw [total_of_differences _ (fun _ => t/2) (fun i j e => by rw [pair i j e]; ring)]
    norm_num [Five]
    ring
  obtain ⟨p,h⟩ := F.full t (by linarith) 0
  obtain ⟨m,h'⟩ := F.full (-t) (by linarith) 0
  rw [assess_apply F.u t _ F.z rfl, sum, sub_eq_add_neg F.z, ← neg_smul,
    E.winner _ p, E.winner _ m, h, h'] at good
  linarith

end Envelope


/- Choosing paired coordinates in the common kernel. -/

def Opposite (V : Submodule ℝ (Vec n)) (i j : Fin n) :=
  ∀ x ∈ V, x i = -x j

def Detects (V : Submodule ℝ (Vec n)) (T : Finset (Fin n)) :=
  (∀ i ∈ T, ∃ j, Opposite V i j) ∧
  ∀ x ∈ V, (∀ i ∈ T, x i = 0) → x = 0

omit [NeZero n] in
/-- Perturb inside V, preserving any prescribed open condition,
until every coordinate cancellation holds identically on V. -/
lemma avoid (V : Submodule ℝ (Vec n)) (U : Set (Vec n)) (ho : IsOpen U)
    (x : Vec n) (hx : x ∈ V) (hu : x ∈ U) (S : Finset (Fin n × Fin n)) :
    ∃ y ∈ V, y ∈ U ∧ ∀ p ∈ S, y p.1 ≠ -y p.2 ∨ Opposite V p.1 p.2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, hx, hu, by simp⟩
  | @insert p S _ ih =>
    obtain ⟨y,hv,hy,h⟩ := ih
    by_cases eq : y p.1 ≠ -y p.2 ∨ Opposite V p.1 p.2
    · exact ⟨y,hv,hy,(forall_mem_insert _ _ _).mpr ⟨eq,h⟩⟩
    have e := not_not.mp (not_or.mp eq).1
    have ne := (not_or.mp eq).2
    unfold Opposite at ne
    push Not at ne
    obtain ⟨z,hz,hne⟩ := ne
    let f (t : ℝ) := y + t • z
    have cont : Continuous f := by unfold f; fun_prop
    have lim : Tendsto f (𝓝[>] 0) (𝓝 y) := by
      simpa [f] using cont.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
    have keep : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r ∈ S, f t r.1 ≠ -f t r.2 ∨ Opposite V r.1 r.2 := by
      refine (eventually_all_finset S).mpr fun r hr => ?_
      rcases h r hr with h | h
      · have openN : IsOpen {w : Vec n | w r.1 ≠ -w r.2} :=
          isOpen_ne_fun (continuous_apply _) (continuous_apply _).neg
        exact (lim.eventually (openN.eventually_mem h)).mono fun _ hh => Or.inl hh
      · exact Eventually.of_forall fun _ => Or.inr h
    have plus : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,hU,hS⟩ := (plus.and ((lim.eventually (ho.eventually_mem hy)).and keep)).exists
    refine ⟨f t, V.add_mem hv (V.smul_mem t hz), hU,
      (forall_mem_insert _ _ _).mpr ⟨Or.inl ?_,hS⟩⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    intro bad
    exact hne (mul_left_cancel₀ ht.ne' (by linarith))

lemma separates (V : Submodule ℝ (Vec n))
    (bal : ∀ x ∈ V, peak x = peak (-x)) :
    ∃ T, Detects V T := by
  classical
  let T := univ.filter (fun i => ∃ j, Opposite V i j)
  refine ⟨T,fun i hi => (mem_filter.mp hi).2,?_⟩
  intro x hx h
  have upper (z : Vec n) (hz : z ∈ V) (hzero : ∀ i ∈ T, z i = 0) (i) : z i ≤ 0 := by
    by_contra! posi
    let U := {w : Vec n | ∀ k ∈ T, w k < w i}
    have ho : IsOpen U := by
      have eq : U = ⋂ k ∈ T, {w : Vec n | w k < w i} := by ext; simp [U]
      rw [eq]
      exact isOpen_biInter_finset fun _ _ => isOpen_lt (continuous_apply _) (continuous_apply _)
    have hu : z ∈ U := fun k hk => (hzero k hk).trans_lt posi
    obtain ⟨y,hy,hU,ht⟩ := avoid V U ho z hz hu univ
    obtain ⟨a,ha⟩ := peak_at y
    obtain ⟨b,hb⟩ := peak_at (-y)
    have hit : y a = -y b := ha.symm.trans ((bal y hy).trans hb)
    have mem : a ∈ T := mem_filter.mpr ⟨mem_univ _, b,
      (ht (a,b) (mem_univ _)).resolve_left (not_not.mpr hit)⟩
    exact (hU a mem).not_ge ((peak_ge y i).trans_eq ha)
  ext i
  exact le_antisymm (upper x hx h i)
    (neg_nonpos.mp (upper (-x) (V.neg_mem hx) (by intro k hk; rw [Pi.neg_apply, h k hk, neg_zero]) i))


structure Coords (V : Submodule ℝ (Vec n)) where
  T : Finset (Fin n)
  det : Detects V T
  other : ↥T → Fin n
  opp : ∀ i, Opposite V i.val (other i)
  dual : ↥T → Vec n
  mem : ∀ i, dual i ∈ V
  eval : ∀ i j : T, dual i j.val = if i = j then 1 else 0

lemma coordinates (V : Submodule ℝ (Vec n)) (bal : ∀ x ∈ V, peak x = peak (-x)) :
    Nonempty (Coords V) := by
  classical
  let U := univ.filter (Detects V)
  obtain ⟨S,hS⟩ := separates V bal
  obtain ⟨T,hT,mini⟩ := U.exists_min_image card ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩⟩
  have det := (mem_filter.mp hT).2
  choose opp H using fun i : T => det.1 i i.property
  have vec (i : T) : ∃ x ∈ V, ∀ j : T, x j.val = if i = j then 1 else 0 := by
    have fails : ¬(∀ x ∈ V, (∀ j ∈ T.erase i.val, x j = 0) → x = 0) := by
      intro h
      have mem : T.erase i.val ∈ U := mem_filter.mpr ⟨mem_univ _,
        fun k hk => det.1 k (mem_erase.mp hk).2, h⟩
      exact (card_erase_lt_of_mem i.property).not_ge (mini _ mem)
    push Not at fails
    obtain ⟨x,hx,hz,ne⟩ := fails
    have nz : x i.val ≠ 0 := by
      intro e
      apply ne
      refine det.2 x hx fun j hj => ?_
      by_cases hji : j = i.val
      · rwa [hji]
      exact hz _ (mem_erase.mpr ⟨hji,hj⟩)
    refine ⟨(x i.val)⁻¹ • x, V.smul_mem _ hx, ?_⟩
    intro j
    rw [Pi.smul_apply, smul_eq_mul]
    split
    · subst j; exact inv_mul_cancel₀ nz
    · rename_i h
      rw [hz j.val (mem_erase.mpr ⟨fun eq => h (Subtype.ext eq.symm), j.property⟩), mul_zero]
  choose dual mem ev using vec
  exact ⟨T,det,opp,H,dual,mem,ev⟩

namespace Coords
omit [NeZero n]

variable {V : Submodule ℝ (Vec n)} (C : Coords V)

lemma minus (i j : C.T) : C.dual i (C.other j) = -(if i = j then 1 else 0) := by
  rw [← C.eval, C.opp j _ (C.mem i), neg_neg]

def labels : ↥C.T ⊕ ↥C.T → Fin n := Sum.elim Subtype.val C.other

lemma distinct : Function.Injective C.labels := by
  have cross (i j : C.T) : i.val ≠ C.other j := by
    intro e
    have bad := congrArg (C.dual i) e
    rw [C.eval i i, C.minus, ite_eq_left rfl] at bad
    split_ifs at bad <;> norm_num at bad
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (cross i j e).elim
  · exact (cross j i e.symm).elim
  · have eq : C.other i = C.other j := e
    have h := congrArg (C.dual i) eq
    rw [C.minus, C.minus, ite_eq_left rfl] at h
    by_contra ne
    rw [ite_eq_right (show i ≠ j from fun hj => ne (congrArg Sum.inr hj))] at h
    norm_num at h

def paired := univ.image C.labels

lemma count : C.paired.card = 2 * C.T.card := by
  rw [paired, card_image_of_injective _ C.distinct, card_univ, Fintype.card_sum,
      Fintype.card_coe, two_mul]

lemma limit : 2 * C.T.card ≤ n := by
  simpa [C.count] using card_le_univ C.paired

include C in
lemma spare [NeZero n] (h : n ≤ 2 * C.T.card + 1) :
    ∃ e : Fin n, ∀ l : Fin n, l = e ∨ ∃ i : C.T, l = i.val ∨ l = C.other i := by
  have small : C.pairedᶜ.card ≤ 1 := by
    rw [card_compl, C.count, Fintype.card_fin]
    omega
  have sp : ∃ e : Fin n, ∀ l ∈ C.pairedᶜ, l = e := by
    by_cases ex : C.pairedᶜ.Nonempty
    · obtain ⟨e,he⟩ := ex
      exact ⟨e,fun l hl => card_le_one.mp small l hl e he⟩
    · exact ⟨0,fun l hl => (ex ⟨l,hl⟩).elim⟩
  obtain ⟨e,he⟩ := sp
  refine ⟨e,fun l => ?_⟩
  by_cases hl : l ∈ C.paired
  · obtain ⟨i, _, hi⟩ := mem_image.mp hl
    rcases i with i|i
    · exact Or.inr ⟨i, Or.inl hi.symm⟩
    · exact Or.inr ⟨i, Or.inr hi.symm⟩
  exact Or.inl (he _ (mem_compl.mpr hl))


lemma toFrame [NeZero n] (big : 5 ≤ C.T.card) (full : n ≤ 2 * C.T.card + 1) :
    Nonempty (Frame V) := by
  obtain ⟨e,he⟩ := C.spare full
  have pick (i : C.T) : ∃ s : Spike V, (s.lo = i.val ∨ s.lo = C.other i) ∧
      ∀ j : C.T, i ≠ j → s.u j.val = 0 ∧ s.u (C.other j) = 0 := by
    have diag : C.dual i i.val = 1 := by rw [C.eval, ite_eq_left rfl]
    have off : C.dual i (C.other i) = -1 := by rw [C.minus, ite_eq_left rfl]
    have zero (j : C.T) (ne : i ≠ j) : C.dual i j.val = 0 ∧ C.dual i (C.other j) = 0 := by
      simp [C.eval, C.minus, ne]
    rcases le_total 0 (C.dual i e) with posi | neg
    · refine ⟨⟨i.val,C.other i,C.dual i,C.mem i,diag,off,?_,C.opp i⟩,Or.inr rfl,zero⟩
      intro k hk
      rcases he k with rfl | ⟨j,rfl|rfl⟩
      · exact posi
      · rw [C.eval]; split <;> norm_num
      · exact (zero j (fun ij => hk (congrArg C.other ij.symm))).2.ge
    · have flip : Opposite V (C.other i) i.val := by
        intro x hx
        rw [C.opp i x hx, neg_neg]
      refine ⟨⟨C.other i,i.val,-C.dual i,V.neg_mem (C.mem i),by simp [off],
        by simp [diag],?_,flip⟩,Or.inl rfl,?_⟩
      · intro k hk
        rw [Pi.neg_apply, neg_nonneg]
        rcases he k with rfl | ⟨j,rfl|rfl⟩
        · exact neg
        · exact (zero j (fun ij => hk (congrArg Subtype.val ij.symm))).1.le
        · rw [C.minus]; split <;> norm_num
      · intro j ne
        change (-C.dual i) j.val = 0 ∧ (-C.dual i) (C.other j) = 0
        simp [(zero j ne).1, (zero j ne).2]
  choose s lo rest using pick
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Five) (β := ↥C.T)
    (by simpa [Five] using big)
  refine ⟨fun i => s (ι i), ?_⟩
  intro i j ne
  rcases lo (ι j) with h|h
  · rw [h]; exact (rest _ _ (ι.injective.ne ne)).1
  · rw [h]; exact (rest _ _ (ι.injective.ne ne)).2

end Coords

theorem Envelope.bound (E : Envelope n q) (hn : 10 ≤ n) : n + 4 ≤ 2*q := by
  by_contra! small
  obtain ⟨C⟩ := coordinates E.V (fun _ h => E.balanced h)
  let ev : Vec n →ₗ[ℝ] (↥C.T → ℝ) := LinearMap.pi fun i => LinearMap.proj i.val
  let H := E.tests.prod ev
  have ker (x : Vec n) (hx : H x = 0) : x = 0 :=
    C.det.2 x (show E.tests x = 0 from congrArg Prod.fst hx)
      fun i hi => congrArg (fun z => z.2 ⟨i,hi⟩) hx
  have inj : Function.Injective H := fun x y h => sub_eq_zero.mp
    (ker (x-y) (by rw [map_sub, h, sub_self]))
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Vec, finrank_prod, finrank_pi, finrank_self, Fintype.card_fin,
    Fintype.card_coe] at rank
  have size := C.limit
  have count := E.card
  have surj : Function.Surjective H := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp only [Vec, finrank_prod, finrank_pi, finrank_self, Fintype.card_fin,
          Fintype.card_coe]; omega)).mp inj
  obtain ⟨F⟩ := C.toFrame (by omega) (by omega)
  refine E.obstruction F fun z => ?_
  obtain ⟨x,hx⟩ := surj (z,0)
  exact ⟨x,congrArg Prod.fst hx⟩


/- Analytic input. A first-layer rectifier along an affine ray has
an eventual slope and an intercept depending on the slope sign. -/

def cut (a x : ℝ) := if 0 < a then x else if a = 0 then pos x else 0

lemma pos_sub (x : ℝ) : pos x - pos (-x) = x := by
  unfold pos
  rcases le_total 0 x with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]

lemma ray (a x : ℝ) :
    ∀ᶠ t : ℝ in atTop, pos (t*a+x) = t*pos a + cut a x := by
  rcases lt_trichotomy 0 a with h|h|h
  · filter_upwards [(tendsto_id.atTop_mul_const h).eventually (eventually_ge_atTop (-x))] with t ht
    change -x ≤ t*a at ht
    simp [pos, cut, h, max_eq_right h.le, max_eq_right (show 0 ≤ t*a+x by linarith)]
  · subst a; simp [pos, cut]
  · filter_upwards [(tendsto_id.atTop_mul_const_of_neg h).eventually (eventually_le_atBot (-x))]
      with t ht
    change t*a ≤ -x at ht
    simp [pos, cut, h.not_gt, h.ne, max_eq_left h.le, max_eq_left (show t*a+x ≤ 0 by linarith)]

omit [NeZero n] in
lemma Regular.weight {g : Vec n → ℝ} (h : Regular g) (c : ℝ) :
    Regular (fun x => c * g x) := by
  refine ⟨continuous_const.mul h.cont, fun z => ?_⟩
  obtain ⟨L,hL⟩ := h.diff z
  refine ⟨c • L, fun u => ?_⟩
  filter_upwards [hL u] with t ht
  rw [← mul_sub, ht, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [NeZero n] in
lemma Regular.sum {ι : Type} (S : Finset ι) (g : ι → Vec n → ℝ)
    (h : ∀ i ∈ S, Regular (g i)) :
    Regular (fun x => ∑ i ∈ S, g i x) := by
  classical
  refine ⟨continuous_finsetSum S (fun i hi => (h i hi).cont),fun z => ?_⟩
  have get (i) : ∃ D : Form n, ∀ u, ∀ᶠ t : ℝ in 𝓝[>] 0,
      i ∈ S → g i (z + t • u) - g i (z - t • u) = t * D u := by
    by_cases hi : i ∈ S
    · obtain ⟨D,H⟩ := (h i hi).diff z
      exact ⟨D,fun u => (H u).mono fun _ e _ => e⟩
    exact ⟨0,fun _ => Eventually.of_forall fun _ h' => (hi h').elim⟩
  choose D hd using get
  refine ⟨∑ i ∈ S, D i, fun u => ?_⟩
  have hall := (eventually_all_finset S).mpr fun i _ => hd i u
  filter_upwards [hall] with t ht
  rw [← sum_sub_distrib, LinearMap.sum_apply, mul_sum]
  exact sum_congr rfl fun i hi => ht i hi hi

omit [NeZero n] in
lemma reg_linear (L : Form n) : Regular L := by
  refine ⟨L.continuous_of_finiteDimensional,fun z => ⟨(2:ℝ) • L,fun u => ?_⟩⟩
  exact Eventually.of_forall fun t => by
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

omit [NeZero n] in
lemma reg_pos (L : Form n) : Regular (pos ∘ L) := by
  refine ⟨continuous_const.max L.continuous_of_finiteDimensional, fun z => ?_⟩
  have lim (u : Vec n) : Tendsto (fun t : ℝ => t * L u) (𝓝[>] 0) (𝓝 0) := by
    have f : Continuous (fun t : ℝ => t * L u) := by fun_prop
    simpa using f.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  rcases lt_trichotomy 0 (L z) with h|h|h
  · refine ⟨(2:ℝ) • L,fun u => ?_⟩
    filter_upwards [(lim u).eventually (eventually_lt_nhds h),
      (lim u).eventually (lt_mem_nhds (neg_neg_of_pos h))] with t ht ht'
    change t * L u < L z at ht
    change -L z < t * L u at ht'
    simp only [Function.comp_apply, pos, map_add, map_sub, map_smul, LinearMap.smul_apply,
      smul_eq_mul, max_eq_right (show 0 ≤ L z + t * L u by linarith),
      max_eq_right (sub_nonneg.mpr ht.le)]
    ring
  · refine ⟨L,fun u => Eventually.of_forall fun t => ?_⟩
    simp only [Function.comp_apply, map_add, map_sub, map_smul, smul_eq_mul, ← h,
      zero_add, zero_sub, pos_sub]
  · refine ⟨0,fun u => ?_⟩
    filter_upwards [(lim u).eventually (lt_mem_nhds h),
      (lim u).eventually (eventually_lt_nhds (neg_pos.mpr h))] with t ht ht'
    change L z < t * L u at ht
    change t * L u < -L z at ht'
    simp only [Function.comp_apply, pos, map_add, map_sub, map_smul, LinearMap.zero_apply,
      smul_eq_mul, max_eq_left (show L z + t * L u ≤ 0 by linarith),
      max_eq_left (sub_nonpos.mpr ht.le), sub_self, mul_zero]

omit [NeZero n] in
lemma reg_cut (a : ℝ) (L : Form n) : Regular (fun x => cut a (L x)) := by
  unfold cut
  by_cases h : 0 < a
  · simp only [h, ite_true]; exact reg_linear L
  by_cases e : a = 0
  · simp only [e,lt_self_iff_false,ite_false,ite_true]; exact reg_pos L
  · simp only [h,e,ite_false]; exact reg_linear (0 : Form n)


variable {p : ℕ}

lemma sum_ray (w a b : Vec p) :
    ∀ᶠ t : ℝ in atTop, ∑ i, w i * pos (t*a i+b i) =
      t * (∑ i, w i * pos (a i)) + ∑ i, w i * cut (a i) (b i) := by
  have step := eventually_all.mpr (fun i => ray (a i) (b i))
  filter_upwards [step] with t ht
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ht i]
  ring

lemma compare_affine {a b c d : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, t*a+b = t*c+d) : a = c ∧ b = d := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 h
  have e := hs s le_rfl
  have g := hs (s+1) (by linarith)
  have q : a = c := by linarith
  exact ⟨q, by rw [q] at e; linarith⟩

structure Net (n p q : ℕ) where
  w : Fin p → Form n
  U : Fin q → Vec p
  v : Vec q

namespace Net

variable (A : Net n p q)

def eval (a : Vec p) (b : Vec q) (c : ℝ) (x : Vec n) :=
  (∑ j, A.v j * pos ((∑ i, A.U j i * pos (A.w i x + a i)) + b j)) + c

def slope (z : Vec n) (j : Fin q) := ∑ i, A.U j i * pos (A.w i z)

def part (z x : Vec n) (a : Vec p) (j : Fin q) :=
  ∑ i, A.U j i * cut (A.w i z) (A.w i x + a i)

def G (z : Vec n) (j : Fin q) (x : Vec n) :=
  ∑ i, A.U j i * cut (A.w i z) (A.w i x)

def homogeneous (z : Vec n) := ∑ j, A.v j * pos (A.slope z j)

omit [NeZero n] in
lemma expand (a : Vec p) (b : Vec q) (c : ℝ) (z x : Vec n) :
    ∀ᶠ t : ℝ in atTop, A.eval a b c (t • z + x) =
    t * A.homogeneous z + ((∑ j, A.v j * cut (A.slope z j) (A.part z x a j + b j)) + c) := by
  let B := fun j => A.part z x a j + b j
  have inner : ∀ᶠ t : ℝ in atTop, ∀ j,
      (∑ i, A.U j i * pos (A.w i (t • z + x) + a i)) + b j =
        t * A.slope z j + B j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [sum_ray (A.U j) (fun i => A.w i z) (fun i => A.w i x + a i)] with t h
    simp only [map_add, map_smul, smul_eq_mul, add_assoc]
    rw [h]
    exact add_assoc _ _ _
  filter_upwards [inner, sum_ray A.v (A.slope z) B] with t hi ho
  unfold eval
  simp_rw [hi]
  rw [ho]
  exact add_assoc _ _ _

lemma recession (a : Vec p) (b : Vec q) (c : ℝ) (h : ∀ x, A.eval a b c x = peak x)
    (z : Vec n) : A.homogeneous z = peak z := by
  obtain ⟨i,hi⟩ := peak_at z
  refine (compare_affine (d := 0) (b := (∑ j, A.v j * cut (A.slope z j)
    (A.part z 0 a j + b j)) + c) ?_).1
  filter_upwards [A.expand a b c z 0, eventually_ge_atTop (0 : ℝ)] with t ht hpos
  rw [← ht, h, add_zero, add_zero, hi]
  have eq : peak (t • z) = (t • z) i := by
    apply peak_eq
    exact fun k => mul_le_mul_of_nonneg_left ((peak_ge z k).trans_eq hi) hpos
  exact eq

lemma diagonal (h : ∀ z, A.homogeneous z = peak z) (d : ℝ) :
    A.homogeneous (fun _ => d) = d ∧
    ∀ x, peak x = ∑ j, A.v j * cut (A.slope (fun _ => d) j) (A.G (fun _ => d) j x) := by
  let z : Vec n := fun _ => d
  refine ⟨(h z).trans (peak_eq (i := 0) fun _ => le_rfl),fun x => ?_⟩
  obtain ⟨i, hi⟩ := peak_at x
  have ev : ∀ᶠ t : ℝ in atTop, t * A.homogeneous z +
      (∑ j, A.v j * cut (A.slope z j) (A.G z j x)) = t*d + peak x := by
    filter_upwards [A.expand 0 0 0 z x] with t ht
    have base (y : Vec n) : A.eval 0 0 0 y = peak y := by
      simpa only [homogeneous, eval, slope, Pi.zero_apply, add_zero] using h y
    have pp : peak (t • z + x) = t*d + peak x := by
      rw [hi]
      exact peak_eq (i := i) fun k => add_le_add le_rfl ((peak_ge x k).trans_eq hi)
    rw [base, pp] at ht
    simpa only [part, G, Pi.zero_apply, add_zero] using ht.symm
  exact (compare_affine ev).2.symm

omit [NeZero n] in
lemma regular (z : Vec n) (j : Fin q) : Regular (A.G z j) :=
  Regular.sum univ (fun i x => A.U j i * cut (A.w i z) (A.w i x))
    fun _ _ => (reg_cut _ _).weight _

end Net


lemma cut_shift (a x : ℝ) :
    cut a x - cut a (-x) = (if 0 < a then 2 else if a = 0 then 1 else 0) * x := by
  unfold cut
  split_ifs <;> first | rw [pos_sub]; ring | ring

lemma cut_opposite (a x : ℝ) : cut a x - cut (-a) (-x) = x := by
  unfold cut
  rcases lt_trichotomy 0 a with h|h|h
  · simp [h, h.ne', h.not_gt]
  · subst a; simp [pos_sub]
  · simp [h, h.not_gt, h.ne]

def delta (v : Vec q) (J : Finset (Fin q)) (b : Fin q → Form n)
    (G : Fin q → Vec n → ℝ) (x : Vec n) :=
  ∑ j ∈ J, v j * (pos (G j x) - pos (G j x - b j x))

omit [NeZero n] in
lemma delta_eq (v : Vec q) (J : Finset (Fin q)) (b : Fin q → Form n)
    (G H : Fin q → Vec n → ℝ) (D : ∀ j x, G j x - H j (-x) = b j x) (x : Vec n) :
    delta v J b G x = (∑ j ∈ J, v j * pos (G j x)) - ∑ j ∈ J, v j * pos (H j (-x)) := by
  rw [delta, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← D, sub_sub_cancel, mul_sub]

structure AtEnd (v : Vec q) (a : Vec q) (G : Fin q → Vec n → ℝ) : Prop where
  reg : ∀ j, Regular (G j)
  linear : ∃ b : Fin q → Form n, ∀ j x, G j x - G j (-x) = b j x
  eq : ∀ x, peak x = ∑ j, v j * cut (a j) (G j x)

theorem Net.atEnd (A : Net n p q) (h : ∀ x, A.homogeneous x = peak x) (d : ℝ) :
    AtEnd A.v (A.slope (fun _ => d)) (A.G (fun _ => d)) := by
  let z : Vec n := fun _ => d
  let c (i) : ℝ := if 0 < A.w i z then 2 else if A.w i z = 0 then 1 else 0
  refine ⟨A.regular _, ⟨fun j => ∑ i, (A.U j i * c i) • A.w i, ?_⟩, (A.diagonal h d).2⟩
  intro j x
  simp only [Net.G, map_neg, ← sum_sub_distrib, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  exact sum_congr rfl fun i _ => by rw [← mul_sub, cut_shift, mul_assoc]

omit [NeZero n] in
lemma Net.antipodes (A : Net n p q) (z : Vec n) :
    ∃ b : Fin q → Form n, ∀ j x, A.G z j x - A.G (-z) j (-x) = b j x := by
  refine ⟨fun j => ∑ i, A.U j i • A.w i, ?_⟩
  intro j x
  simp only [Net.G, map_neg, ← sum_sub_distrib, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  exact sum_congr rfl fun i _ => by rw [← mul_sub, cut_opposite]

theorem many_slopes {v a : Vec q} {G : Fin q → Vec n → ℝ}
    (h : AtEnd v a G) (i k) (hi : a i ≠ 0) (hk : a k ≠ 0) (ne : i ≠ k) :
    Nonempty (Envelope n q) := by
  let J := univ.filter fun j => a j = 0
  let I := univ.filter fun j => a j ≠ 0
  have size : J.card + 2 ≤ q := by
    have lo : 2 ≤ I.card := one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,
      k,mem_filter.mpr ⟨mem_univ _,hk⟩,ne⟩
    have eq : J.card + I.card = q :=
      (card_filter_add_card_filter_not (s := univ) (fun j => a j = 0)).trans
        (card_univ.trans (Fintype.card_fin _))
    omega
  obtain ⟨b, hb⟩ := h.linear
  let w j := if 0 < a j then v j else 0
  let P (x) := ∑ j ∈ I, w j * G j x
  let L : Form n := ∑ j ∈ I, w j • b j
  have split (x) : peak x = P x + ∑ j ∈ J, v j * pos (G j x) := by
    rw [h.eq, ← sum_filter_add_sum_filter_not univ (fun j => a j = 0), add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    · intro j hj
      have e := (mem_filter.mp hj).2
      simp only [cut, w, e, ite_false]
      split <;> simp
    · intro j hj
      simp [(mem_filter.mp hj).2, cut]
  have base : Regular P := Regular.sum I (fun j x => w j * G j x)
    fun j _ => (h.reg j).weight _
  refine ⟨J, size, L, b, v, G, P, base, fun j _ => h.reg j, ?_,fun x _ _ => split x⟩
  intro x
  change oddPeak x ≤ L x + delta v J b G x
  have eq : P x - P (-x) = L x := by
    unfold P L
    rw [← sum_sub_distrib, LinearMap.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub, hb, LinearMap.smul_apply, smul_eq_mul]
  rw [oddPeak, split, split, delta_eq _ _ _ _ _ hb, ← eq]
  exact le_of_eq (by ring)


omit [NeZero n] in
lemma Regular.add {f g : Vec n → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x + g x) := by
  refine ⟨hf.cont.add hg.cont,fun z => ?_⟩
  obtain ⟨D,hd⟩ := hf.diff z
  obtain ⟨L,hl⟩ := hg.diff z
  refine ⟨D + L,fun u => ?_⟩
  filter_upwards [hd u, hl u] with t ht he
  rw [LinearMap.add_apply, mul_add, ← ht, ← he]
  ring

lemma AtEnd.split {v a : Vec q} {G : Fin q → Vec n → ℝ} (h : AtEnd v a G)
    (i k) (hi : 0 < a i) (others : ∀ j, j ≠ i → a j = 0) (ne : i ≠ k) (x : Vec n) :
    peak x = (∑ j ∈ univ \ {i,k}, v j * pos (G j x)) +
      (v i * G i x + v k * pos (G k x)) := by
  have sub : ({i,k} : Finset (Fin q)) ⊆ univ := subset_univ _
  rw [h.eq, ← sum_sdiff sub, sum_pair ne]
  have skip (j) (e : j ≠ i) : cut (a j) (G j x) = pos (G j x) := by simp [others j e, cut]
  rw [skip k ne.symm, show cut (a i) (G i x) = G i x by simp [cut, hi]]
  refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
  rw [skip j fun e => (mem_sdiff.mp hj).2 (by simp [e])]

/-- In the single-active-row case an envelope inequality replaces equality.
The two discarded negative parts vanish identically on its kernel. -/
theorem two_ends {v a d : Vec q} {G H : Fin q → Vec n → ℝ}
    (ha : AtEnd v a G) (hd : AtEnd v d H)
    (b : Fin q → Form n) (hb : ∀ j x, G j x - H j (-x) = b j x)
    (i k) (ai : 0 < a i) (dk : 0 < d k) (vi : 0 < v i) (vk : v k < 0)
    (aa : ∀ j, j ≠ i → a j = 0) (dd : ∀ j, j ≠ k → d j = 0) :
    Nonempty (Envelope n q) := by
  have ne : i ≠ k := by rintro rfl; linarith
  let J := (univ : Finset (Fin q)) \ {i,k}
  have sub : ({i,k} : Finset (Fin q)) ⊆ univ := subset_univ _
  have size : J.card + 2 ≤ q := by
    have two := card_le_card sub
    rw [card_pair ne, card_univ, Fintype.card_fin] at two
    unfold J
    rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin, card_pair ne]
    omega
  let L : Form n := v i • b i + v k • b k
  let P (x) := v i * G i x + v k * G k x
  have base : Regular P := ((ha.reg i).weight _).add ((ha.reg k).weight _)
  have pos1 (x : Vec n) : 0 ≤ v i * (pos (H i (-x)) - H i (-x)) :=
    mul_nonneg vi.le (sub_nonneg.mpr (le_max_right _ _))
  have pos2 (x : Vec n) : v k * (pos (G k x) - G k x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg vk.le (sub_nonneg.mpr (le_max_right _ _))
  have ident (x : Vec n) :
      oddPeak x = L x + delta v J b G x - v i * (pos (H i (-x)) - H i (-x)) +
        v k * (pos (G k x) - G k x) := by
    rw [oddPeak, ha.split i k ai aa ne, hd.split k i dk dd ne.symm, pair_comm k i,
      delta_eq v J b G H hb]
    simp only [L, J, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ← hb]
    ring
  have upper (x) : oddPeak x ≤ L x + delta v J b G x := by
    rw [ident]
    linarith [pos1 x,pos2 x]
  refine ⟨J,size,L,b,v,G,P,base,fun j _ => ha.reg j,upper,?_⟩
  intro x lx bx
  have null (y) (ly : L y = 0) (by' : ∀ j ∈ J, b j y = 0) :
      L y + delta v J b G y = 0 := by
    rw [ly, zero_add, delta]
    exact sum_eq_zero fun j hj => by rw [by' j hj, sub_zero, sub_self, mul_zero]
  have upper' := upper (-x)
  rw [null _ (by rw [map_neg, lx, neg_zero]) (by intro j hj; rw [map_neg, bx j hj, neg_zero]),
      oddPeak, neg_neg] at upper'
  have eq := ident x
  rw [oddPeak, null _ lx bx] at eq
  have zero : v k * (pos (G k x) - G k x) = 0 := by
    linarith [pos1 x,pos2 x]
  have hit := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left vk.ne)
  change peak x = _ + ∑ j ∈ univ \ {i,k}, _
  rw [ha.split i k ai aa ne, hit, add_comm]

theorem Net.envelope (A : Net n p q) (h : ∀ x, A.homogeneous x = peak x) :
    Nonempty (Envelope n q) := by
  let z : Vec n := fun _ => 1
  let a := A.slope z
  let d := A.slope (-z)
  have first : (∑ j, A.v j * pos (a j)) = 1 := (A.diagonal h 1).1
  have last : (∑ j, A.v j * pos (d j)) = -1 := (A.diagonal h (-1)).1
  have left : ∃ i, 0 < a i ∧ 0 < A.v i := by
    by_contra! none
    have low : (∑ j, A.v j * pos (a j)) ≤ 0 := by
      refine sum_nonpos fun j _ => ?_
      rcases le_or_gt (a j) 0 with e|e
      · simp [pos, max_eq_left e]
      exact mul_nonpos_of_nonpos_of_nonneg (none j e) (le_max_left _ _)
    linarith
  have right : ∃ k, 0 < d k ∧ A.v k < 0 := by
    by_contra! none
    have low : 0 ≤ ∑ j, A.v j * pos (d j) := by
      refine sum_nonneg fun j _ => ?_
      rcases le_or_gt (d j) 0 with e|e
      · simp [pos, max_eq_left e]
      exact mul_nonneg (none j e) (le_max_left _ _)
    linarith
  obtain ⟨i,ai,vi⟩ := left
  obtain ⟨k,dk,vk⟩ := right
  have ha : AtEnd A.v a (A.G z) := A.atEnd h 1
  have hd : AtEnd A.v d (A.G (-z)) := A.atEnd h (-1)
  by_cases aa : ∀ j, j ≠ i → a j = 0
  · by_cases dd : ∀ j, j ≠ k → d j = 0
    · obtain ⟨b,hb⟩ := A.antipodes z
      exact two_ends ha hd b hb i k ai dk vi vk aa dd
    push Not at dd
    obtain ⟨j,e,ne⟩ := dd
    exact many_slopes hd j k ne dk.ne' e
  push Not at aa
  obtain ⟨j,e,ne⟩ := aa
  exact many_slopes ha j i ne ai.ne' e

def row (w : Vec n) : Form n :=
  ∑ i, w i • (LinearMap.proj i : Form n)

omit [NeZero n] in
lemma row_value (w x : Vec n) : row w x = ∑ i, w i * x i := by
  simp only [row, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- No choice of first width can saturate the earlier lower bound
once ten coordinates are available. -/
theorem max_width (hn : 10 ≤ n) (W : Fin p → Vec n) (a : Vec p) (U : Fin q → Vec p)
    (b v : Vec q) (c : ℝ)
    (works : ∀ x : Vec n, ∃ i, (∀ j, x j ≤ x i) ∧
      (∑ j, v j * max 0 ((∑ k, U j k * max 0 ((∑ l, W k l * x l) + a k)) + b j)) + c = x i) :
    n + 4 ≤ 2*q := by
  let A : Net n p q := ⟨fun i => row (W i), U, v⟩
  have h (x : Vec n) : A.eval a b c x = peak x := by
    obtain ⟨i,hi,eq⟩ := works x
    rw [peak_eq hi]
    simpa only [Net.eval, A, row_value, pos] using eq
  obtain ⟨E⟩ := A.envelope (A.recession a b c h)
  exact E.bound hn

end MaxSaturation
end

theorem Conjectures.ReluMaxWidth.SecondLayerSaturation : (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let IsMax : (N : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N f => ∀ x : Fin N → ℝ, ∃ i : Fin N, (∀ j, x j ≤ x i) ∧ f x = x i
    let Rep : (N p q : ℕ) → Prop :=
      fun N p q => ∃ W a U b v c, IsMax N (F N p q W a U b v c)
    ∀ N p q : ℕ, 10 ≤ N → Rep N p q → N + 4 ≤ 2 * q) := by
  intro F IsMax Rep N p q hn rep
  obtain ⟨W,a,U,b,v,c,works⟩ := rep
  let _ : NeZero N := ⟨by omega⟩
  exact MaxSaturation.max_width hn W a U b v c works
