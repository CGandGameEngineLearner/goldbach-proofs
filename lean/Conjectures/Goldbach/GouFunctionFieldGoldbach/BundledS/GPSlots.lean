import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPCharges
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPGenerators
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTransitions

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPPowers
section
-- Adapted from DswStepPerturbedSawinSum/Powers by @xiao-qiu-qiu 10423e4295.

/- RankBudget -/
section
open Finset
noncomputable section
namespace GpFruit.Rank

variable {n r m d L : ℕ}

def positiveRank (m : ℕ) (H : ℕ → ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ i ∈ range m, H h (i+1)

def totalRank (m : ℕ) (H : ℕ → ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ i ∈ range (m+1), H h i

def RankData (r m d L : ℕ) (H D : ℕ → ℕ → ℕ) : Prop :=
  ∀ h ≤ L, D h 0 = 0 ∧ D h (m+1) = 0 ∧
    ∀ i ≤ m, chainRank r m d h i = H h i + D h i + D h (i+1)

lemma boundaries_cancel (D : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range (m+1), (-1 : ℤ)^i * ((D i : ℤ) + D (i+1))) =
      D 0 + (-1 : ℤ)^m * D (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

lemma RankData.euler_eq {H D : ℕ → ℕ → ℕ} (hC : RankData r m d L H D)
    (hd : d < m-1) {h : ℕ} (hh : h ≤ L) :
    euler r m d h = ∑ i ∈ range (m+1), (-1 : ℤ)^i * H h i := by
  obtain ⟨h0, h1, hsum⟩ := hC h hh
  have he := boundaries_cancel (D h) m
  rw [h0, h1, Nat.cast_zero, mul_zero, add_zero] at he
  rw [euler_chain hd]
  conv_rhs => rw [← add_zero (∑ i ∈ range (m+1), (-1 : ℤ)^i * H h i), ← he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [hsum i (Nat.le_of_lt_succ (mem_range.mp hi))]
  push_cast
  ring

lemma top_le (H : ℕ → ℕ → ℕ) (m h : ℕ) (x : ℤ)
    (he : x = ∑ i ∈ range (m+1), (-1 : ℤ)^i * H h i) :
    H h 0 ≤ x.natAbs + positiveRank m H h := by
  rw [sum_range_succ', pow_zero, one_mul] at he
  have ht : (∑ i ∈ range m, (-1 : ℤ)^(i+1) * H h (i+1)).natAbs ≤
      positiveRank m H h := by
    have hh := Finset.abs_sum_le_sum_abs
      (fun i => (-1 : ℤ)^(i+1) * H h (i+1)) (range m)
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast] at hh
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs, positiveRank, Nat.cast_sum]
    exact hh
  omega

theorem RankData.total_le {H D : ℕ → ℕ → ℕ} (hC : RankData r m d L H D)
    (hd : d < m-1) {h : ℕ} (hh : h ≤ L) :
    totalRank m H h ≤ (euler r m d h).natAbs + 2 * positiveRank m H h := by
  have ht := top_le H m h _ (hC.euler_eq hd hh)
  rw [totalRank, sum_range_succ']
  unfold positiveRank at *
  omega

theorem rank_le {B E : ℕ → ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1)
    (hb : ∀ h ≤ L, B h ≤ (euler r m d h).natAbs + 2 * E h) :
    (∑ h ∈ range (L+1), B h) ≤ weight r m d + 2 * ∑ h ∈ range (L+1), E h := by
  calc
    _ ≤ ∑ h ∈ range (L+1), ((euler r m d h).natAbs + 2 * E h) :=
      sum_le_sum fun h hh => hb h (Nat.le_of_lt_succ (mem_range.mp hh))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact Nat.add_le_add_right (euler_weight hm hr hd _) _

theorem mass_cutoff {c R : ℕ} (B : ℕ → ℕ) (hc : R ≤ c * (L+1)) :
    Nuclear.mass c R B ≤ R * ∑ h ∈ range (L+1), B h := by
  let f (h : ℕ) := B h * (R - c * h)
  have hs : (∑ h ∈ range (R+L+1), f h) = ∑ h ∈ range (L+1), f h := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    have hle := hc.trans (Nat.mul_le_mul_left c (by omega : L+1 ≤ i))
    simp [f, Nat.sub_eq_zero_of_le hle]
  calc
    Nuclear.mass c R B ≤ ∑ h ∈ range (R+L+1), f h :=
      sum_le_sum_of_subset (range_mono (by omega : R ≤ R+L+1))
    _ ≤ _ := by
      rw [hs, mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_comm R]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem euler_slope (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (c R : ℕ) :
    Nuclear.mass c R (fun h => (euler r m d h).natAbs) ≤ R * weight r m d := by
  rw [Nuclear.mass]
  calc
    _ ≤ ∑ h ∈ range R, R * (euler r m d h).natAbs := by
      apply sum_le_sum
      intro h _
      rw [mul_comm R]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (euler_weight hm hr hd R)

def heightLimit (s : ℕ) : ℕ := (s+1)/2+2

lemma height_spec (s : ℕ) :
    s+3 ≤ 2 * heightLimit s ∧ heightLimit s ≤ s+3 := by
  unfold heightLimit
  omega

theorem mass_bounds {B : ℕ → ℕ} {s K : ℕ}
    (hb : (∑ h ∈ range (heightLimit s + 1), B h) ≤ K) :
    Nuclear.mass 2 (s+3) B ≤ (s+3) * K ∧
      2 * Nuclear.mass 1 (heightLimit s) B ≤ (s+3) * (2*K) := by
  have hs := height_spec s
  constructor
  · exact (mass_cutoff B (by omega : s+3 ≤ 2 * (heightLimit s + 1))).trans
      (Nat.mul_le_mul_left _ hb)
  · have h := mass_cutoff B (by omega : heightLimit s ≤ 1 * (heightLimit s + 1))
    rw [mul_left_comm (s+3) 2 K]
    exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul hs.2 hb))

theorem polynomial_budget {C P : ℕ} {B E : ℕ → ℕ}
    (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (hn : 2*(1+2*C) ≤ n+1)
    (hb : ∀ h ≤ heightLimit (r-m), B h ≤ (euler r m d h).natAbs + 2 * E h)
    (hp : (∑ h ∈ range (heightLimit (r-m)+1), E h) ≤
      C * (n+1)^P * weight r m d) :
    2 * (∑ h ∈ range (heightLimit (r-m)+1), B h) ≤
      (n+1)^(P+1) * weight r m d := by
  have hw : weight r m d ≤ (n+1)^P * weight r m d :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n))
  have h := rank_le hm hr hd hb
  calc
    _ ≤ 2 * ((n+1)^P * weight r m d + 2 * (C * (n+1)^P * weight r m d)) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.add_le_add hw (Nat.mul_le_mul_left _ hp)))
    _ = 2 * (1+2*C) * ((n+1)^P * weight r m d) := by ring
    _ ≤ (n+1) * ((n+1)^P * weight r m d) := Nat.mul_le_mul_right _ hn
    _ = _ := by rw [pow_succ]; ring

theorem RankData.slope_budget {H D : ℕ → ℕ → ℕ} {B : ℕ → ℕ} {C P : ℕ}
    (hC : RankData r m d (heightLimit (r-m)) H D)
    (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (hn : 2*(1+2*C) ≤ n+1)
    (hb : ∀ h ≤ heightLimit (r-m), B h ≤ totalRank m H h)
    (hp : (∑ h ∈ range (heightLimit (r-m)+1), positiveRank m H h) ≤
      C * (n+1)^P * weight r m d) :
    Nuclear.mass 2 (r-m+3) B ≤ (r-m+3) * ((n+1)^(P+1) * weight r m d) ∧
      2 * Nuclear.mass 1 (heightLimit (r-m)) B ≤
        (r-m+3) * ((n+1)^(P+1) * weight r m d) := by
  have hsum := polynomial_budget hm hr hd hn
    (fun h hh => (hb h hh).trans (hC.total_le hd hh)) hp
  have h := mass_bounds (B := B) (s := r-m) le_rfl
  exact ⟨h.1.trans (Nat.mul_le_mul_left _ (by omega)), h.2.trans (Nat.mul_le_mul_left _ hsum)⟩

open PowerSeries

/- The signed rank within a column layer counts one shared parameter
monomial. The sign of the column direction itself is kept separate. -/
def layerTerm (r b d a h t : ℕ) : ℤ :=
  coeff h ((b.choose t : PowerSeries ℤ) *
    (wedgeCount (b+1) (t+a) d (X : PowerSeries ℤ) *
      symCount (b+1) (t+a) (r-d) (X : PowerSeries ℤ)) *
    geom 1 ^ (b+1))

lemma ordered_alternating (r b d a h : ℕ) :
    orderedEuler r b d a h =
      ∑ t ∈ range (b+1), (-1 : ℤ)^t * layerTerm r b d a h t := by
  rw [orderedEuler, cutHilbert_expand, sum_mul, map_sum]
  apply sum_congr rfl
  intro t _
  have hs : (-1 : PowerSeries ℤ)^t = C ((-1 : ℤ)^t) := by
    rw [map_pow, map_neg, map_one]
  rw [hs, mul_assoc (C _) _ (_ * _), mul_assoc (C _), coeff_C_mul, layerTerm]

def layerCell (b a h t : ℕ) (u v : ℕ × ℕ) : ℕ :=
  if u.2 + v.2 ≤ h then
    b.choose t * (wedgeMultiplicity (b+1) (t+a) u.1 u.2 *
      symMultiplicity (b+1) (t+a) v.1 v.2) *
        Nat.multichoose (b+1) (h-(u.2+v.2))
  else 0

private lemma wedge_piece (m t : ℕ) (u : ℕ × ℕ) :
    (((m-t).choose u.1 : PowerSeries ℤ) *
        (if t = 0 then (-X) ^ u.2 else X ^ u.2 * ((t-1).choose u.2 : PowerSeries ℤ))) =
      (wedgeMultiplicity m t u.1 u.2 : PowerSeries ℤ) *
        (if t = 0 then (-1) ^ u.2 else 1) * X ^ u.2 := by
  unfold wedgeMultiplicity
  have hs : (-X : PowerSeries ℤ) ^ u.2 = (-1)^u.2 * X ^ u.2 := by
    rw [← mul_pow, neg_one_mul]
  rw [hs]
  split <;> push_cast <;> ring

private lemma sym_piece (m t : ℕ) (v : ℕ × ℕ) :
    ((Nat.multichoose (m-t) v.1 : PowerSeries ℤ) *
        (if t = 0 then (-X)^v.2 * (Nat.choose 1 v.2 : PowerSeries ℤ)
         else X^v.2 * (Nat.multichoose (t-1) v.2 : PowerSeries ℤ))) =
      (symMultiplicity m t v.1 v.2 : PowerSeries ℤ) *
        (if t = 0 then (-1) ^ v.2 else 1) * X ^ v.2 := by
  unfold symMultiplicity
  have hs : (-X : PowerSeries ℤ) ^ v.2 = (-1)^v.2 * X ^ v.2 := by
    rw [← mul_pow, neg_one_mul]
  rw [hs]
  split <;> push_cast <;> ring

lemma layerTerm_cells (r b d a h t : ℕ) :
    layerTerm r b d a h t =
      ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal (r-d),
        (if t+a = 0 then (-1 : ℤ)^(u.2+v.2) else 1) * layerCell b a h t u v := by
  rw [layerTerm, wedgeCount, symCount, sum_mul, mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum, mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro v _
  rw [wedge_piece, sym_piece]
  let w := wedgeMultiplicity (b+1) (t+a) u.1 u.2
  let y := symMultiplicity (b+1) (t+a) v.1 v.2
  have he :
      (b.choose t : PowerSeries ℤ) * ((w : PowerSeries ℤ) *
        (if t+a = 0 then (-1)^u.2 else 1) * X^u.2 *
        ((y : PowerSeries ℤ) * (if t+a = 0 then (-1)^v.2 else 1) * X^v.2)) =
      C (if t+a = 0 then (-1 : ℤ)^(u.2+v.2) else 1) *
        (((b.choose t * (w*y) : ℕ) : PowerSeries ℤ) * X^(u.2+v.2)) := by
    split
    · rw [map_pow, map_neg, map_one]
      simp only [Nat.cast_mul, pow_add]
      ring
    · rw [map_one]
      simp only [Nat.cast_mul, pow_add]
      ring
  rw [he, mul_assoc, mul_assoc, coeff_C_mul, coeff_natCast_mul, coeff_X_pow_mul',
    coeff_geom_pow, one_pow, one_mul, layerCell]
  split_ifs <;> simp [w, y]

lemma layerTerm_nonneg (r b d a h t : ℕ) (ht : 0 < t+a) :
    0 ≤ layerTerm r b d a h t := by
  rw [layerTerm_cells]
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro v _
  rw [ite_eq_right ht.ne', one_mul]
  exact Int.natCast_nonneg _

/- At a fixed height let D t be the rank of the outgoing boundary.
An exact positive part leaves only the ordinary quotient in degree zero. -/
def ExactCut (r b d a h n : ℕ) (D : ℕ → ℕ) : Prop :=
  D 0 = 0 ∧ D (b+1) = 0 ∧ ∀ t ≤ b,
    layerTerm r b d a h t = ((D t : ℤ) + D (t+1)) + (if t = 0 then (n : ℤ) else 0)

theorem ExactCut.rank_eq {r b d a h n : ℕ} {D : ℕ → ℕ} (he : ExactCut r b d a h n D) :
    orderedEuler r b d a h = n := by
  obtain ⟨h0,h1,hd⟩ := he
  have hc : (∑ i ∈ range (b+1), (-1 : ℤ)^i * ((D i : ℤ) + D (i+1))) = 0 := by
    rw [boundaries_cancel, h0, h1, Nat.cast_zero, mul_zero, add_zero]
  rw [ordered_alternating]
  calc
    _ = ∑ t ∈ range (b+1), ((-1 : ℤ)^t * ((D t : ℤ) + D (t+1)) +
          (if t = 0 then (n : ℤ) else 0)) := by
      apply sum_congr rfl
      intro t ht
      rw [hd t (Nat.le_of_lt_succ (mem_range.mp ht)), mul_add]
      by_cases hz : t = 0 <;> simp [hz]
    _ = _ := by rw [sum_add_distrib, hc]; simp

theorem ExactCut.rank_le {r b d a h n : ℕ} {D : ℕ → ℕ}
    (he : ExactCut r b d a h n D) (hr : b < r) (hd : d < b) (ha : a ≤ 1) :
    n ≤ columnBound r b d := by
  apply Int.ofNat_le.mp
  rw [← he.rank_eq]
  interval_cases a
  · exact (left_bounds hr hd h).2
  · exact (right_bounds hr.le hd.le h).2

section

open Module
variable {F : Type*} [Field F] {V : ℕ → Type*}
  [∀ t, AddCommGroup (V t)] [∀ t, Module F (V t)] [∀ t, FiniteDimensional F (V t)]

theorem exactCut_of_maps {b a h : ℕ} (f : ∀ t, V (t+1) →ₗ[F] V t)
    (htop : f b = 0)
    (hex : ∀ t < b, LinearMap.ker (f t) = LinearMap.range (f (t+1)))
    (hdim : ∀ t ≤ b, layerTerm r b d a h t = (finrank F (V t) : ℤ)) :
    ∃ D, ExactCut r b d a h (finrank F (V 0 ⧸ LinearMap.range (f 0))) D := by
  let D : ℕ → ℕ := fun t => if t = 0 then 0 else finrank F (LinearMap.range (f (t-1)))
  have ds (t : ℕ) : D (t+1) = finrank F (LinearMap.range (f t)) := by
    simp [D]
  have h0 : D 0 = 0 := by simp [D]
  refine ⟨D, h0, ?_, ?_⟩
  · rw [ds, htop]
    simp
  · intro t ht
    rw [hdim t ht, ds]
    cases t with
    | zero =>
      have hz := (LinearMap.range (f 0)).finrank_quotient_add_finrank
      rw [h0, ite_eq_left rfl]
      omega
    | succ t =>
      have hx := (f t).finrank_range_add_finrank_ker
      rw [hex t (by omega)] at hx
      rw [ds, ite_eq_right (Nat.succ_ne_zero t)]
      omega

theorem ordered_homology_bound {b a h : ℕ} (hr : b < r) (hd : d < b) (ha : a ≤ 1)
    (f : ∀ t, V (t+1) →ₗ[F] V t)
    (htop : f b = 0)
    (hex : ∀ t < b, LinearMap.ker (f t) = LinearMap.range (f (t+1)))
    (hdim : ∀ t ≤ b, layerTerm r b d a h t = (finrank F (V t) : ℤ)) :
    finrank F (V 0 ⧸ LinearMap.range (f 0)) ≤ columnBound r b d := by
  obtain ⟨D,hD⟩ := exactCut_of_maps f htop hex hdim
  exact hD.rank_le hr hd ha

end

/- The flag enumeration also gives the same constant. A zero occupancy
has zero contribution, so the sum can include all weak compositions. -/
lemma slot_coeff (n : ℕ) :
    coeff n (X * geom (1 : ℤ) ^ 2) = (n : ℤ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_geom_pow, one_pow, one_mul, Nat.multichoose_two]

theorem all_slots {r b : ℕ} (hr : b ≤ r) :
    (∑ u ∈ finsuppAntidiag (range b) r, ∏ i ∈ range b, u i) =
      Nat.multichoose (b+b) (r-b) := by
  have hc := PowerSeries.coeff_pow b r (X * geom (1 : ℤ) ^ 2)
  rw [mul_pow, ← pow_mul, two_mul, coeff_X_pow_mul', ite_eq_left hr, coeff_geom_pow,
    one_pow, one_mul] at hc
  simp only [slot_coeff] at hc
  exact_mod_cast hc.symm

theorem marked_slots {r b : ℕ} (hr : b ≤ r) (d : ℕ) :
    (∑ _mark ∈ (range b).powersetCard d,
      ∑ u ∈ finsuppAntidiag (range b) r, ∏ i ∈ range b, u i) = columnBound r b d := by
  rw [sum_const, card_powersetCard, card_range, smul_eq_mul, all_slots hr, columnBound]

def endpoint (r m d : ℕ) : ℕ :=
  m * (r-m+2) * columnBound r (m-1) d

theorem cut_sum_le {r m d a : ℕ} (hr : m ≤ r) (hd : d < m-1) (ha : a ≤ 1)
    (N : Fin m → ℕ → ℕ)
    (he : ∀ j h, h ≤ r-m+1 → ∃ D, ExactCut r (m-1) d a h (N j h) D) :
    (∑ j, ∑ h ∈ range (r-m+2), N j h) ≤ endpoint r m d := by
  calc
    _ ≤ ∑ _j : Fin m, ∑ _h ∈ range (r-m+2), columnBound r (m-1) d := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro h hh
      rw [mem_range] at hh
      obtain ⟨D,hD⟩ := he j h (by omega)
      exact hD.rank_le (by omega) hd ha
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_range, card_univ, Fintype.card_fin,
        endpoint, mul_assoc, Nat.cast_id]

end GpFruit.Rank
end
end

/- NuclearStages -/
section
open Module GammaDwork Finset
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear

section FilteredRank

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

def Within (U : Submodule K X) (n : ℕ) : Prop :=
  FiniteDimensional K U ∧ finrank K U ≤ n

theorem Within.zero : Within (⊥ : Submodule K X) 0 := ⟨inferInstance,by simp⟩

theorem Within.sub {U V : Submodule K X} {n : ℕ} (h : Within V n)
    (hu : U ≤ V) : Within U n := by
  have hf := h.1
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion hu)
    (Submodule.inclusion_injective _),(Submodule.finrank_mono hu).trans h.2⟩

theorem Within.sup {U V : Submodule K X} {m n : ℕ}
    (hu : Within U m) (hv : Within V n) : Within (U ⊔ V) (m+n) := by
  obtain ⟨hf,hm⟩ := hu
  obtain ⟨hg,hn⟩ := hv
  refine ⟨inferInstance,?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

theorem Within.sum {I : Type} (s : Finset I) (U : I → Submodule K X)
    (n : I → ℕ) (h : ∀ i, Within (U i) (n i)) : Within (s.sup U) (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Within.zero (K := K) (X := X))
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact (h i).sup ih

/- A symbolic boundary need only land in the previous height.
   The number of additional dimensions is then bounded by the
   homogeneous degree zero homology. -/
theorem Within.layer {Y Z : Type} [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Y]
    {U V : Submodule K X} {m n : ℕ} (hu : Within U m)
    (D : Z →ₗ[K] Y) (F : Y →ₗ[K] X)
    (he : ∀ z, F (D z) ∈ U) (hc : V ≤ U ⊔ F.range)
    (hr : finrank K (Y ⧸ D.range) ≤ n) : Within V (m+n) := by
  let g := U.mkQ.comp F
  have hd : D.range ≤ g.ker := by
    rintro _ ⟨z,rfl⟩
    change U.mkQ (F (D z)) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact he z
  have hker := Submodule.finrank_mono hd
  have hD := D.range.finrank_quotient_add_finrank
  have hg := g.finrank_range_add_finrank_ker
  have heq : F.range.map U.mkQ = g.range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨F y,⟨y,rfl⟩,rfl⟩
  have hdim := quotient_dimension F.range U
  rw [heq,inf_comm] at hdim
  obtain ⟨hf,hU⟩ := hu
  refine Within.sub (V := U ⊔ F.range) ⟨inferInstance,?_⟩ hc
  have h := Submodule.finrank_sup_add_finrank_inf_eq U F.range
  omega

def LayerCost (U V : Submodule K X) (c : ℕ) : Prop :=
  ∀ n, Within U n → Within V (n+c)

theorem ordered_layer {r m d a h : ℕ} (hr : m ≤ r) (hd : d < m-1) (ha : a ≤ 1)
    {Y : ℕ → Type} [∀ t, AddCommGroup (Y t)] [∀ t, Module K (Y t)]
    [∀ t, FiniteDimensional K (Y t)] {U V : Submodule K X}
    (D : ∀ t, Y (t+1) →ₗ[K] Y t) (F : Y 0 →ₗ[K] X)
    (he : ∀ z, F (D 0 z) ∈ U) (hc : V ≤ U ⊔ F.range)
    (htop : D (m-1) = 0)
    (hex : ∀ t < m-1, (D t).ker = (D (t+1)).range)
    (hdim : ∀ t ≤ m-1, Rank.layerTerm r (m-1) d a h t = (finrank K (Y t) : ℤ)) :
    LayerCost U V (Rank.columnBound r (m-1) d) := by
  intro n hn
  exact hn.layer (D 0) F he hc
    (Rank.ordered_homology_bound (r := r) (by omega) hd ha D htop hex hdim)

def lowSum {m : ℕ} (U : Fin m → ℕ → Submodule K X) (h : ℕ) :=
  Finset.univ.sup (fun i => U i h)

theorem ordered_low {r m d : ℕ} (U : Fin m → ℕ → Submodule K X)
    (hzero : ∀ i, U i 0 = ⊥)
    (hstep : ∀ i h, h ≤ r-m+1 → LayerCost (U i h) (U i (h+1)) (Rank.columnBound r (m-1) d)) :
    Within (lowSum U (r-m+2)) (Rank.endpoint r m d) := by
  let c := Rank.columnBound r (m-1) d
  have hi (i : Fin m) (n : ℕ) (hn : n ≤ r-m+2) : Within (U i n) (n*c) := by
    induction n with
    | zero =>
      rw [hzero,zero_mul]
      exact Within.zero
    | succ n ih =>
      rw [Nat.succ_mul]
      exact hstep i n (by omega) _ (ih (by omega))
  have hx := Within.sum univ (fun i => U i (r-m+2)) (fun _ => (r-m+2)*c)
    (fun i => hi i _ le_rfl)
  simpa only [lowSum,Rank.endpoint,c,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_assoc] using hx

end FilteredRank

section Phases

variable {p : ℕ} [Fact p.Prime] {r : ℂ_[p]} {b d e : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ_[p] X]
variable [AddCommGroup Y] [Module ℂ_[p] Y] [AddCommGroup Z] [Module ℂ_[p] Z]

/- A path may change the ambient type, the closed relation space and
   the set of low coordinates at every step. -/
def PathBound (D : Disk ℂ_[p] X) (E : Disk ℂ_[p] Y) (T : X →ₗ[ℂ_[p]] Y)
    (r : ℂ_[p]) (b d : ℕ) : Prop :=
  ∀ n (j : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] X),
    (D.preimage j).travel (E.preimage (T.comp j)) r b d

variable {D : Disk ℂ_[p] X} {E : Disk ℂ_[p] Y} {F : Disk ℂ_[p] Z}
variable {T : X →ₗ[ℂ_[p]] Y} {S : Y →ₗ[ℂ_[p]] Z}

theorem PathBound.start (D : Disk ℂ_[p] X) (r : ℂ_[p]) (b : ℕ) :
    PathBound D D LinearMap.id r b 0 := fun _ j => Disk.stationary (D.preimage j) r b

theorem PathBound.single (h : Passage D (E.preimage T) r b) :
    PathBound D E T r b 1 := by
  intro n j M hm
  rw [pow_one]
  exact h n j M hm

theorem PathBound.comp (g : PathBound E F S r b e) (f : PathBound D E T r b d) :
    PathBound D F (S.comp T) r b (d+e) := by
  intro n j A ha
  obtain ⟨B,hB,h₁⟩ := f n j A ha
  obtain ⟨C,hC,h₂⟩ := g n (T.comp j) B hB
  refine ⟨C,hC,?_⟩
  rw [pow_add,mul_pow,mul_pow]
  calc
    _ = ‖A.det‖ * (‖r‖^d)^(Fintype.card (Fin n)) * (‖r‖^e)^(Fintype.card (Fin n)) := by ring
    _ ≤ ‖B.det‖ * (‖r‖^d)^b * (‖r‖^e)^(Fintype.card (Fin n)) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = ‖B.det‖ * (‖r‖^e)^(Fintype.card (Fin n)) * (‖r‖^d)^b := by ring
    _ ≤ ‖C.det‖ * (‖r‖^e)^b * (‖r‖^d)^b :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by ring

theorem PathBound.finish {I : Type} {w : I → PosReal}
    {W : Submodule ℂ_[p] (WeightedC0 p I w)} [IsClosed (W : Set (WeightedC0 p I w))]
    {A : Module.End ℂ_[p] (WeightedC0 p I w ⧸ W)}
    (h : PathBound (quotientDisk W) (quotientDisk W) A r b d) :
    HasBudget A (‖r‖^d) b := by
  intro n j hj U hu
  have hd : ((quotientDisk W).preimage j).regular :=
    regular_of_norm _ j hj (fun x => quotientDisk_mem W (j x))
  have he := (h n j).det hd U (fun x hx => by
    change (quotientDisk W).mem (j (U.mulVec x))
    rw [← hu]
    exact hx)
  simpa only [Fintype.card_fin] using he

end Phases

section Quotients

variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {v : J → PosReal}
variable {X Y : Type} [AddCommGroup X] [Module ℂ_[p] X]
variable [AddCommGroup Y] [Module ℂ_[p] Y]
variable {F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v}
variable {U : Submodule ℂ_[p] (WeightedC0 p I w)} {V : Submodule ℂ_[p] (WeightedC0 p J v)}

theorem respects_closure (h : ∀ x ∈ U, F x ∈ V) :
    U.topologicalClosure ≤ V.topologicalClosure.comap F.toLinearMap := by
  have hsub : (U : Set (WeightedC0 p I w)) ⊆ F ⁻¹' closure (V : Set (WeightedC0 p J v)) :=
    fun x hx => subset_closure (h x hx)
  exact fun _ hx => closure_minimal hsub (isClosed_closure.preimage F.continuous) hx

theorem respects_relations
    (D : X →ₗ[ℂ_[p]] WeightedC0 p I w) (E : Y →ₗ[ℂ_[p]] WeightedC0 p J v)
    (hd : ∀ x, ∃ y, F (D x) = E y) (hg : ∀ x ∈ U, F x ∈ V) :
    (D.range ⊔ U).topologicalClosure ≤
      (E.range ⊔ V).topologicalClosure.comap F.toLinearMap := by
  apply respects_closure
  intro x hx
  obtain ⟨_,⟨a,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,hy⟩ := hd a
  rw [map_add,hy]
  exact Submodule.mem_sup.mpr ⟨_,⟨y,rfl⟩,_,hg _ hb,rfl⟩

theorem quotient_path_step {r : ℂ_[p]} {b : ℕ}
    (s : Finset J) (hr : 1 ≤ ‖r‖) (hc : ∀ j, rowSup F j ≤ 1)
    (ht : ∀ j ∉ s, rowSup F j * ‖r‖ ≤ 1)
    (hf : U ≤ V.comap F.toLinearMap)
    (L : Submodule ℂ_[p] (WeightedC0 p J v ⧸ V))
    (hl : Within L b) (he : ∀ y, V.mkQ (truncProj s y) ∈ L) :
    PathBound (quotientDisk U) (quotientDisk V) (U.mapQ V F.toLinearMap hf) r b 1 := by
  have := hl.1
  apply PathBound.single
  exact weighted_passage (W := U) (V := V) (F := F)
    LinearMap.id (U.mapQ V F.toLinearMap hf) s hr hc ht
    (fun x y hy => by
      change U.mkQ y = x at hy
      rw [← hy]
      rfl) L hl.2 he

theorem ordered_path_step {r : ℂ_[p]} {n m d : ℕ}
    (s : Finset J) (hr : 1 ≤ ‖r‖) (hc : ∀ j, rowSup F j ≤ 1)
    (ht : ∀ j ∉ s, rowSup F j * ‖r‖ ≤ 1)
    (hf : U ≤ V.comap F.toLinearMap)
    (L : Fin m → ℕ → Submodule ℂ_[p] (WeightedC0 p J v ⧸ V))
    (hz : ∀ i, L i 0 = ⊥)
    (hs : ∀ i h, h ≤ n-m+1 → LayerCost (L i h) (L i (h+1)) (Rank.columnBound n (m-1) d))
    (he : ∀ y, V.mkQ (truncProj s y) ∈ lowSum L (n-m+2)) :
    PathBound (quotientDisk U) (quotientDisk V) (U.mapQ V F.toLinearMap hf)
      r (Rank.endpoint n m d) 1 :=
  quotient_path_step s hr hc ht hf _ (ordered_low L hz hs) he

theorem mapQ_comp {K : Type} {u : K → PosReal}
    {G : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p K u}
    {W : Submodule ℂ_[p] (WeightedC0 p K u)}
    (hf : U ≤ V.comap F.toLinearMap) (hg : V ≤ W.comap G.toLinearMap)
    (h : U ≤ W.comap (G.comp F).toLinearMap) :
    (V.mapQ W G.toLinearMap hg).comp (U.mapQ V F.toLinearMap hf) =
      U.mapQ W (G.comp F).toLinearMap h := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := U.mkQ_surjective x
  rfl

end Quotients

section Rows

open Filter GammaProg.RH GammaProg.RH.Toric

variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {v : J → PosReal}
variable {s : ℕ}

structure RowCut (F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v)
    (low : Finset J) (R : ℝ) : Prop where
  nuclear : IsNuclear F
  whole : ∀ j, rowSup F j ≤ 1
  high : ∀ j ∉ low, rowSup F j * R ≤ 1

lemma rate_gap (p : ℕ) [Fact p.Prime] (hs : 8 ≤ s) {h : ℕ} (hh : s+2 ≤ h) :
    Raw.Canonical.rate p ^ h * (Real.sqrt p)^(s+3) ≤ 1 := by
  have hp := prime_base p
  have hp' := zero_lt_one.trans hp
  rw [Raw.Canonical.rate,← Real.rpow_neg_one,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp'.le,
    ← Real.rpow_mul_natCast hp'.le,← Real.rpow_add hp']
  apply Real.rpow_le_one_of_one_le_of_nonpos hp.le
  have hs' : (8:ℝ) ≤ s := by exact_mod_cast hs
  have hh' : (s:ℝ)+2 ≤ h := by exact_mod_cast hh
  push_cast
  linarith

theorem cut_of_rows {F : Raw.Space p I →L[ℂ_[p]] Raw.Space p J}
    (low : Finset J) (hs : 8 ≤ s) (hn : IsNuclear F)
    (hc : ∀ j i, ‖matrixEntry F j i‖ ≤ 1)
    (ht : ∀ j ∉ low, ∀ i, ‖matrixEntry F j i‖ ≤ Raw.Canonical.rate p ^ (s+2)) :
    RowCut F low ((Real.sqrt p)^(s+3)) := by
  refine ⟨hn,?_,?_⟩
  · intro j
    apply (rowSup_le_iff zero_le_one).mpr
    intro i
    simpa only [PosReal.one_val,div_one,mul_one] using hc j i
  · intro j hj
    have hj' : rowSup F j ≤ Raw.Canonical.rate p ^ (s+2) := by
      apply (rowSup_le_iff (pow_nonneg (Raw.Canonical.rate_pos p).le _)).mpr
      intro i
      simpa only [PosReal.one_val,div_one,mul_one] using ht j hj i
    exact (mul_le_mul_of_nonneg_right hj' (by positivity)).trans (rate_gap p hs le_rfl)

theorem cut_of_height {F : Raw.Space p I →L[ℂ_[p]] Raw.Space p J}
    (ht : J → ℕ) (hfinite : Tendsto ht cofinite atTop)
    (low : Finset J) (hs : 8 ≤ s) (hl : ∀ j ∉ low, s+2 ≤ ht j)
    (h : ∀ i j, ‖matrixEntry F j i‖ ≤ Raw.Canonical.rate p ^ ht j) :
    RowCut F low ((Real.sqrt p)^(s+3)) := by
  have hp := Raw.Canonical.rate_pos p
  have hu := Raw.Canonical.rate_lt_one p
  have hn : IsNuclear F := by
    refine IsNuclear.of_tendsto_row_bound (b := fun j => Raw.Canonical.rate p ^ ht j)
      (fun j => pow_nonneg hp.le _) (fun j i => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hu).comp hfinite)
    simpa only [PosReal.one_val,div_one,mul_one] using h i j
  exact cut_of_rows low hs hn (fun j i => (h i j).trans (pow_le_one₀ hp.le hu.le))
    (fun j hj i => (h i j).trans (pow_le_pow_of_le_one hp.le hu.le (hl j hj)))

end Rows


section CompletedRows

open Filter Rank
variable {p : ℕ} [Fact p.Prime] {I J E : Type} {s : ℕ}

/- The integral basis used in completed presentations is the same
   normalized column as the one used by the operator norm. -/
theorem travel_cut {F : Tate.Ball p I →L[ℂ_[p]] Tate.Ball p J}
    {h : J → ℕ} (hf : Tate.Travel (Raw.Canonical.rate p) h F)
    (hp : Tendsto h cofinite atTop) (hs : 8 ≤ s) (low : Finset J)
    (hl : ∀ j ∉ low, s+2 ≤ h j) : RowCut F low ((Real.sqrt p)^(s+3)) :=
  cut_of_height h hp low hs hl hf

theorem finite_height {h : J → ℕ} (hp : ∀ n, {x | h x < n}.Finite) :
    Tendsto h cofinite atTop := by
  refine tendsto_atTop.2 fun n => ?_
  rw [eventually_cofinite]
  exact (hp n).subset fun _ hx => lt_of_not_ge hx

theorem word_finite [Fintype E] [Fintype J] (w : E → ℕ) (n : ℕ) :
    {z : E × (J →₀ ℕ) | Tate.wordWeight w z < n}.Finite := by
  apply (Set.finite_univ.prod (Finsupp.finite_of_degree_lt (σ := J) n)).subset
  intro z hz
  exact ⟨Set.mem_univ _,(Nat.le_add_left _ _).trans_lt hz⟩

def wordLow [Fintype E] [Fintype J] (w : E → ℕ) (s : ℕ) : Finset (E × (J →₀ ℕ)) :=
  (word_finite (J := J) w (s+2)).toFinset

theorem word_cut [Fintype E] [Fintype J] {w : E → ℕ}
    {F : Tate.Ball p I →L[ℂ_[p]] Tate.Ball p (E × (J →₀ ℕ))}
    (hf : Tate.Travel (Raw.Canonical.rate p) (Tate.wordWeight w) F) (hs : 8 ≤ s) :
    RowCut F (wordLow w s) ((Real.sqrt p)^(s+3)) :=
  travel_cut hf (finite_height (word_finite w)) hs _
    (fun _ hx => le_of_not_gt fun h => hx ((word_finite (J := J) w (s+2)).mem_toFinset.mpr h))

variable {B : Type} [Fintype B]

def lineHeight (t s : ℕ) (z : Line.Index B) : ℕ :=
  if Line.usable t z then Line.indexWeight z else s+2+z.1.degree+z.2

theorem line_finite (t s n : ℕ) : {z : Line.Index B | lineHeight t s z < n}.Finite := by
  apply ((Finsupp.finite_of_degree_lt (σ := B) n).prod
    (range (n+Fintype.card B)).finite_toSet).subset
  intro z hz
  change lineHeight t s z < n at hz
  refine ⟨?_,mem_range.mpr ?_⟩
  · change z.1.degree < n
    unfold lineHeight Line.indexWeight at hz
    split at hz <;> omega
  · unfold lineHeight Line.indexWeight at hz
    split at hz
    · rename_i hi
      unfold Line.usable at hi
      omega
    · omega

def lineLow (B : Type) [Fintype B] (t s : ℕ) : Finset (Line.Index B) :=
  (line_finite (B := B) t s (s+2)).toFinset

theorem line_low_iff {z : Line.Index B} {t : ℕ} :
    z ∈ lineLow B t s ↔ Line.usable t z ∧ Line.indexWeight z ≤ s+1 := by
  rw [lineLow,Set.Finite.mem_toFinset]
  change lineHeight t s z < s+2 ↔ _
  unfold lineHeight
  by_cases hi : Line.usable t z
  · rw [ite_eq_left hi,and_iff_right hi]
    omega
  · rw [ite_eq_right hi]
    constructor
    · intro h
      omega
    · exact fun h => (hi h.1).elim

theorem line_cut {t : ℕ} {F : Tate.Ball p I →L[ℂ_[p]] Tate.Ball p (Line.Index B)}
    (hf : Tate.Travel (Raw.Canonical.rate p) Line.indexWeight F)
    (hv : ∀ i j, ¬ Line.usable t j → F (Tate.basis p i) j = 0) (hs : 8 ≤ s) :
    RowCut F (lineLow B t s) ((Real.sqrt p)^(s+3)) := by
  refine travel_cut (h := lineHeight t s) ?_ (finite_height (line_finite t s)) hs _
    (fun _ hx => le_of_not_gt fun h => hx ((line_finite (B := B) t s (s+2)).mem_toFinset.mpr h))
  intro i j
  unfold lineHeight
  split
  · exact hf i j
  · rename_i hj
    rw [hv _ _ hj,norm_zero]
    exact pow_nonneg (Raw.Canonical.rate_pos p).le _

end CompletedRows

end GpFruit.Nuclear
end
end

/- NuclearDirect -/
section
open GammaDwork Module Finset
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear

variable {p : ℕ} [Fact p.Prime] {r : ℂ_[p]} {b d n : ℕ} {R : ℝ}

section Transport

variable {I J K : Type} {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
variable {U : Submodule ℂ_[p] (WeightedC0 p I w)} {V : Submodule ℂ_[p] (WeightedC0 p J v)}
variable {W : Submodule ℂ_[p] (WeightedC0 p K u)}
variable {F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v}
variable {G : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p K u}

def Carries (U : Submodule ℂ_[p] (WeightedC0 p I w))
    (V : Submodule ℂ_[p] (WeightedC0 p J v))
    (F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v) (r : ℂ_[p]) (b n : ℕ) : Prop :=
  ∃ h : U ≤ V.comap F.toLinearMap,
    PathBound (quotientDisk U) (quotientDisk V) (U.mapQ V F.toLinearMap h) r b n

theorem Carries.start (U : Submodule ℂ_[p] (WeightedC0 p I w)) (r : ℂ_[p]) (b : ℕ) :
    Carries U U 1 r b 0 := by
  have h : U ≤ U.comap (1 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w).toLinearMap :=
    fun _ hx => hx
  refine ⟨h,?_⟩
  have he : U.mapQ U (1 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w).toLinearMap h =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := U.mkQ_surjective x
    rfl
  rw [he]
  exact PathBound.start _ _ _

theorem Carries.comp (hg : Carries V W G r b d) (hf : Carries U V F r b n) :
    Carries U W (G.comp F) r b (n+d) := by
  obtain ⟨hG,hg⟩ := hg
  obtain ⟨hF,hf⟩ := hf
  have h : U ≤ W.comap (G.comp F).toLinearMap := fun _ hx => hG (hF hx)
  refine ⟨h,?_⟩
  rw [← mapQ_comp hF hG h]
  exact hg.comp hf

theorem RowCut.carries {s : Finset J} (h : RowCut F s ‖r‖)
    (hr : 1 ≤ ‖r‖) (hf : U ≤ V.comap F.toLinearMap)
    (L : Submodule ℂ_[p] (WeightedC0 p J v ⧸ V))
    (hb : Within L b) (he : ∀ y, V.mkQ (truncProj s y) ∈ L) :
    Carries U V F r b 1 :=
  ⟨hf,quotient_path_step s hr h.whole h.high hf L hb he⟩

theorem RowCut.ordered {s : Finset J} (h : RowCut F s ‖r‖)
    (hr : 1 ≤ ‖r‖) (hf : U ≤ V.comap F.toLinearMap)
    {m t : ℕ} (L : Fin m → ℕ → Submodule ℂ_[p] (WeightedC0 p J v ⧸ V))
    (hz : ∀ i, L i 0 = ⊥)
    (hs : ∀ i h, h ≤ n-m+1 → LayerCost (L i h) (L i (h+1)) (Rank.columnBound n (m-1) t))
    (he : ∀ y, V.mkQ (truncProj s y) ∈ lowSum L (n-m+2)) :
    Carries U V F r (Rank.endpoint n m t) 1 :=
  h.carries hr hf _ (ordered_low L hz hs) he


def columnSpan (V : Submodule ℂ_[p] (WeightedC0 p J v))
    (s : Finset J) {m : ℕ} (tag : J → Fin m) (height : J → ℕ) (i : Fin m) (h : ℕ) :=
  Submodule.span ℂ_[p]
    {x | ∃ j ∈ s, tag j = i ∧ height j < h ∧ x = V.mkQ (WeightedC0.single j 1)}

variable {s : Finset J} {m : ℕ} {tag : J → Fin m} {height : J → ℕ}

lemma columnSpan_zero (i : Fin m) : columnSpan V s tag height i 0 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨_,_,_,hj,_⟩
  exact (Nat.not_lt_zero _ hj).elim

lemma trunc_columns (s : Finset J) (y : WeightedC0 p J v) :
    truncProj s y = ∑ j ∈ s, y j • WeightedC0.single (w := v) j 1 := by
  apply WeightedC0.ext
  intro j
  rw [truncProj_apply,WeightedC0.sum_apply]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj,sum_eq_single_of_mem j hj]
    · rw [WeightedC0.smul_apply,WeightedC0.single_apply_same,mul_one]
    · intro i _ hi
      rw [WeightedC0.smul_apply,WeightedC0.single_apply_ne hi.symm,mul_zero]
  · rw [ite_eq_right hj]
    symm
    apply sum_eq_zero
    intro i hi
    have hne : j ≠ i := fun hji => hj (hji.symm ▸ hi)
    rw [WeightedC0.smul_apply,WeightedC0.single_apply_ne hne,mul_zero]

lemma columnSpan_expansion {H : ℕ} (hh : ∀ j ∈ s, height j < H) (y : WeightedC0 p J v) :
    V.mkQ (truncProj s y) ∈ lowSum (columnSpan V s tag height) H := by
  have he := trunc_columns s y
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [map_smul]
  apply Submodule.smul_mem
  have hi : columnSpan V s tag height (tag j) H ≤ lowSum (columnSpan V s tag height) H :=
    Finset.le_sup (f := fun i => columnSpan V s tag height i H) (mem_univ _)
  exact hi (Submodule.subset_span ⟨j,hj,rfl,hh j hj,rfl⟩)

theorem columnSpan_step {i : Fin m} {h c : ℕ}
    {Y Z : Type} [AddCommGroup Y] [Module ℂ_[p] Y] [FiniteDimensional ℂ_[p] Y]
    [AddCommGroup Z] [Module ℂ_[p] Z]
    (D : Z →ₗ[ℂ_[p]] Y) (g : Y →ₗ[ℂ_[p]] (WeightedC0 p J v ⧸ V))
    (he : ∀ z, g (D z) ∈ columnSpan V s tag height i h)
    (hl : ∀ j ∈ s, tag j = i → height j = h → ∃ x,
      V.mkQ (WeightedC0.single j 1) - g x ∈ columnSpan V s tag height i h)
    (hb : finrank ℂ_[p] (Y ⧸ D.range) ≤ c) :
    LayerCost (columnSpan V s tag height i h) (columnSpan V s tag height i (h+1)) c := by
  intro k hk
  refine hk.layer D g he ?_ hb
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,hij,hh,rfl⟩
  by_cases hlt : height j < h
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j,hj,hij,hlt,rfl⟩)
  obtain ⟨x,hx⟩ := hl j hj hij (by omega)
  exact Submodule.mem_sup.mpr ⟨_,hx,_,⟨x,rfl⟩,sub_add_cancel _ _⟩


def Below (s : Finset J) (tag : J → Fin m) (height : J → ℕ) (i : Fin m)
    (h : ℕ) (x : WeightedC0 p J v) : Prop :=
  ∀ j, x j ≠ 0 → j ∈ s ∧ tag j = i ∧ height j < h

theorem Below.in_span {i : Fin m} {h : ℕ} {x : WeightedC0 p J v}
    (hx : Below s tag height i h x) (V : Submodule ℂ_[p] (WeightedC0 p J v)) :
    V.mkQ x ∈ columnSpan V s tag height i h := by
  let a := s.filter (fun j => tag j = i ∧ height j < h)
  have ha : truncProj a x = x := by
    apply WeightedC0.ext
    intro j
    rw [truncProj_apply]
    split
    · rfl
    · rename_i hj
      symm
      by_contra hne
      exact hj (mem_filter.mpr (hx j hne))
  have he : x = ∑ j ∈ a, x j • WeightedC0.single (w := v) j 1 :=
    ha.symm.trans (trunc_columns a x)
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨hj,hij,hh⟩ := mem_filter.mp hj
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,hij,hh,rfl⟩)

section Projection

variable {X : Type} [AddCommGroup X] [Module ℂ_[p] X]

def coinvariants (D : X →ₗ[ℂ_[p]] WeightedC0 p J v)
    (P : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v) :=
  (D.range ⊔ P.ker).topologicalClosure

variable (D : X →ₗ[ℂ_[p]] WeightedC0 p J v)
    (P : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v)

lemma coinvariant_zero (x : X) : (coinvariants D P).mkQ (D x) = 0 := by
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact subset_closure (show D x ∈ D.range ⊔ P.ker from Submodule.mem_sup_left ⟨x,rfl⟩)

lemma coinvariant_project (hp : ∀ x, P (P x) = P x) (x : WeightedC0 p J v) :
    (coinvariants D P).mkQ (P x) = (coinvariants D P).mkQ x := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  have h : P x - x ∈ P.ker := by
    change P (P x - x) = 0
    rw [map_sub,hp,sub_self]
  exact subset_closure (show P x - x ∈ D.range ⊔ P.ker from Submodule.mem_sup_right h)

/- The two tests are on coordinates before forming the separated quotient.
   The homogeneous maps can use any basis of the character part. -/
theorem projected_column_step {i : Fin m} {h t a : ℕ}
    (hp : ∀ x, P (P x) = P x) (hn : m ≤ n) (ht : t < m-1) (ha : a ≤ 1)
    {Y : ℕ → Type} [∀ k, AddCommGroup (Y k)] [∀ k, Module ℂ_[p] (Y k)]
    [∀ k, FiniteDimensional ℂ_[p] (Y k)]
    (f : ∀ k, Y (k+1) →ₗ[ℂ_[p]] Y k) (g : Y 0 →ₗ[ℂ_[p]] WeightedC0 p J v)
    (he : ∀ z, ∃ u, Below s tag height i h (g (f 0 z) - D u))
    (hl : ∀ j ∈ s, tag j = i → height j = h → ∃ y,
      Below s tag height i h (P (WeightedC0.single j 1) - g y))
    (htop : f (m-1) = 0)
    (hex : ∀ k < m-1, (f k).ker = (f (k+1)).range)
    (hdim : ∀ k ≤ m-1, Rank.layerTerm n (m-1) t a h k = (finrank ℂ_[p] (Y k) : ℤ)) :
    LayerCost (columnSpan (coinvariants D P) s tag height i h)
      (columnSpan (coinvariants D P) s tag height i (h+1)) (Rank.columnBound n (m-1) t) := by
  refine columnSpan_step (f 0) ((coinvariants D P).mkQ.comp g) ?_ ?_
    (Rank.ordered_homology_bound (r := n) (by omega) ht ha f htop hex hdim)
  · intro z
    obtain ⟨u,hu⟩ := he z
    have hq := hu.in_span (coinvariants D P)
    rw [map_sub,coinvariant_zero,sub_zero] at hq
    exact hq
  · intro j hj hj' hh
    obtain ⟨y,hy⟩ := hl j hj hj' hh
    have hq := hy.in_span (coinvariants D P)
    rw [map_sub,coinvariant_project D P hp] at hq
    exact ⟨y,hq⟩

theorem carries_coinvariants {Z : Type} [AddCommGroup Z] [Module ℂ_[p] Z]
    (D' : Z →ₗ[ℂ_[p]] WeightedC0 p I w)
    (P' : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (hd : ∀ z, ∃ x, F (D' z) = D x)
    (hc : ∀ x, P (F x) = F (P' x)) :
    coinvariants D' P' ≤ (coinvariants D P).comap F.toLinearMap := by
  refine respects_relations D' D hd ?_
  intro x hx
  change P (F x) = 0
  rw [hc,show P' x = 0 from hx,map_zero]

end Projection

theorem RowCut.graded {t : ℕ} (h : RowCut F s ‖r‖)
    (hr : 1 ≤ ‖r‖) (hf : U ≤ V.comap F.toLinearMap)
    (hh : ∀ j ∈ s, height j < n-m+2)
    (hs : ∀ i h, h ≤ n-m+1 →
      LayerCost (columnSpan V s tag height i h) (columnSpan V s tag height i (h+1))
        (Rank.columnBound n (m-1) t)) :
    Carries U V F r (Rank.endpoint n m t) 1 :=
  h.ordered hr hf _ columnSpan_zero hs (columnSpan_expansion hh)

end Transport


section Realization

variable {X Y : Type} [AddCommGroup X] [Module ℂ_[p] X]
    [AddCommGroup Y] [Module ℂ_[p] Y]
    {T : Module.End ℂ_[p] X} {S : Module.End ℂ_[p] Y}

theorem HasBudget.restrict (h : HasBudget T R b) (g : Y →ₗ[ℂ_[p]] X)
    (hi : Function.Injective g) (he : ∀ y, g (S y) = T (g y)) :
    HasBudget S R b := by
  intro n e he' M hm
  refine h n (g.comp e) (hi.comp he') M ?_
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← he,hm]

variable {I J : Type} {w : I → PosReal} {v : J → PosReal}
    {A : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    {V : Submodule ℂ_[p] (WeightedC0 p I w)}

/- A compressed cohomology space need not carry the quotient norm.
   The comparison uses only an injective algebraic intertwiner. -/
theorem Carries.realize [IsClosed (V : Set (WeightedC0 p I w))]
    (h : Carries V V A r b d) (g : Y →ₗ[ℂ_[p]] (WeightedC0 p I w ⧸ V))
    (hi : Function.Injective g)
    (he : ∀ y x, g y = V.mkQ x → g (S y) = V.mkQ (A x)) :
    HasBudget S (‖r‖^d) b := by
  obtain ⟨ha,hf⟩ := h
  refine hf.finish.restrict g hi fun y => ?_
  obtain ⟨x,hx⟩ := V.mkQ_surjective (g y)
  exact (he y x hx.symm).trans (congrArg (V.mapQ V A.toLinearMap ha) hx)

theorem Carries.corner (q : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v)
    (s : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p I w)
    (h : Carries q.ker q.ker A r b d) (hs : ∀ y, q (s y) = y) :
    HasBudget (q.comp (A.comp s)).toLinearMap (‖r‖^d) b := by
  let g := q.ker.mkQ.comp s.toLinearMap
  have hf : IsClosed (q.ker : Set (WeightedC0 p I w)) := q.isClosed_ker
  have he (x) : g (q x) = q.ker.mkQ x := by
    change q.ker.mkQ (s (q x)) = q.ker.mkQ x
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
    change q (s (q x) - x) = 0
    rw [map_sub,hs,sub_self]
  have hi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro y hy
    change q.ker.mkQ (s y) = 0 at hy
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hy
    change q (s y) = 0 at hy
    rw [hs] at hy
    exact hy
  obtain ⟨_,hA⟩ := h
  exact hA.finish.restrict g hi fun y => he (A (s y))

end Realization

section RealRows

open GammaProg.RH GammaProg.RH.Toric

variable {I J K : Type} {h : J → ℕ}

theorem branch_sum (s : Finset K) (a : K → ℂ_[p])
    (T : K → Rank.Tate.Ball p I →L[ℂ_[p]] Rank.Tate.Ball p J)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1)
    (ht : ∀ k ∈ s, Rank.Tate.Travel (Raw.Canonical.rate p) h (T k)) :
    Rank.Tate.Travel (Raw.Canonical.rate p) h (∑ k ∈ s, a k • T k) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i j
    rw [sum_empty,zero_apply,WeightedC0.zero_apply,norm_zero]
    exact pow_nonneg (Raw.Canonical.rate_pos p).le _
  | @insert k s hk ih =>
    have hg := ih (fun j hj => ha _ (mem_insert_of_mem hj)) (fun j hj => ht _ (mem_insert_of_mem hj))
    intro i j
    rw [sum_insert hk,add_apply,WeightedC0.add_apply,
      smul_apply,WeightedC0.smul_apply]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (ha k (mem_insert_self _ _))).trans
      (ht k (mem_insert_self _ _) i j)) (hg i j)

end RealRows


/- Phase n is allowed to have different bases, weights and relation
   spaces from phase zero.  The final arrow includes the permutation. -/
structure Fibre where
  index : Type
  weight : index → PosReal

abbrev Fibre.space (A : Fibre) (p : ℕ) [Fact p.Prime] := WeightedC0 p A.index A.weight

namespace Fibre

variable {A B : ℕ → Fibre}
variable (T : ∀ i, (A i).space p →L[ℂ_[p]] (A (i+1)).space p)
variable (S : ∀ i, (B i).space p →L[ℂ_[p]] (B (i+1)).space p)

def run : ∀ i, (A 0).space p →L[ℂ_[p]] (A i).space p
  | 0 => 1
  | i+1 => (T i).comp (run i)

def cycle (n : ℕ) (last : (A n).space p →L[ℂ_[p]] (A 0).space p) :=
  last.comp (run T n)

lemma cycle_nuclear {last : (A n).space p →L[ℂ_[p]] (A 0).space p}
    (hlast : IsNuclear last) : IsNuclear (cycle T n last) :=
  hlast.comp_right _

def block {last : (A n).space p →L[ℂ_[p]] (A 0).space p} (hlast : IsNuclear last) :
    Block p := ⟨_,_,cycle T n last,cycle_nuclear T hlast⟩

theorem carries_run (U : ∀ i, Submodule ℂ_[p] ((A i).space p))
    (h : ∀ i < n, Carries (U i) (U (i+1)) (T i) r b 1) :
    Carries (U 0) (U n) (run T n) r b n := by
  induction n with
  | zero => exact Carries.start _ _ _
  | succ n ih =>
    exact (h n (Nat.lt_succ_self _)).comp (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem carries_cycle (U : ∀ i, Submodule ℂ_[p] ((A i).space p))
    {last : (A n).space p →L[ℂ_[p]] (A 0).space p}
    (h : ∀ i < n, Carries (U i) (U (i+1)) (T i) r b 1)
    (hlast : Carries (U n) (U 0) last r b 1) :
    Carries (U 0) (U 0) (cycle T n last) r b (n+1) :=
  hlast.comp (carries_run T U h)

theorem shrink_run (D : ∀ i, (B i).space p →ₗ[ℂ_[p]] (A i).space p)
    (Z : ∀ i, Submodule ℂ_[p] ((A i).space p)) (hz : ∀ y, D 0 y ∈ Z 0)
    (h : ∀ i < n, Shrink (D i) (D (i+1)) (Z i) (Z (i+1)) (T i) (S i) (1/R)) :
    Shrink (D 0) (D n) (Z 0) (Z n) (run T n) (run S n) (1/R^n) := by
  induction n with
  | zero =>
    rw [pow_zero,div_one]
    refine ⟨zero_le_one,fun _ => rfl,fun _ hx => hx,hz,?_⟩
    intro x _
    exact ⟨0,by rw [run,one_apply_eq_self,map_zero,sub_zero,one_mul]⟩
  | succ n ih =>
    have he : 1/R^(n+1) = 1/R * (1/R^n) := by rw [pow_succ',one_div,one_div,one_div,mul_inv]
    rw [he]
    exact (h n (Nat.lt_succ_self _)).comp (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem shrink_cycle (D : ∀ i, (B i).space p →ₗ[ℂ_[p]] (A i).space p)
    (Z : ∀ i, Submodule ℂ_[p] ((A i).space p))
    {last : (A n).space p →L[ℂ_[p]] (A 0).space p}
    {upper : (B n).space p →L[ℂ_[p]] (B 0).space p}
    (h : ∀ i < n, Shrink (D i) (D (i+1)) (Z i) (Z (i+1)) (T i) (S i) (1/R))
    (hlast : Shrink (D n) (D 0) (Z n) (Z 0) last upper (1/R)) :
    Shrink (D 0) (D 0) (Z 0) (Z 0) (cycle T n last) (cycle S n upper) (1/R^(n+1)) := by
  have he : 1/R^(n+1) = 1/R * (1/R^n) := by rw [pow_succ',one_div,one_div,one_div,mul_inv]
  rw [he]
  exact hlast.comp (shrink_run T S D Z hlast.boundaries h)

end Fibre

namespace PeriodComplex

variable {P M L Q : PeriodComplex p}

theorem Piece.of_shrink (A : Piece P) (hr : 0 < R)
    (h : Shrink A.D A.D A.Z A.Z A.cur.op A.prev.op (1/R)) :
    P.Killed R A.part := by
  refine A.killed fun z hz ht u hu hx => ?_
  rw [norm_inv,← div_eq_inv_mul] at ht
  have hc : ‖z‖ * (1/R) < 1 := by
    rw [mul_one_div,div_lt_one hr]
    exact (one_lt_div (norm_pos_iff.mpr hz)).mp ht
  obtain ⟨y,_,hy⟩ := h.exact_at hc (resolved_nuclear A.cur.nuc hz)
    (resolved_nuclear A.prev.nuc hz) hu hx
  exact ⟨y,hy⟩

/- At the endpoint only the raw period on degree zero, the closed
   relations, and positive cycle representatives enter the input. -/
structure Controlled (P : PeriodComplex p) (r : ℂ_[p]) (b d : ℕ) where
  base : Bottom P
  cost : Carries base.kernel base.kernel base.zero.op r b d
  odd : P.shift.Killed (‖r‖^d) id
  rest : P.Killed (‖r‖^d) base.positive

theorem Deletion.charges (D : Deletion P M L Q)
    (A : Controlled L r b d) (C : Controlled Q.shift r b d) :
    RootBound P.even.op P.odd.op (‖r‖^d) ((‖r‖^d)^b) ∧
    RootBound P.odd.op P.even.op (‖r‖^d) ((‖r‖^d)^b) := by
  have h₁ : IsClosed (A.base.kernel : Set A.base.zero.space) := isClosed_closure
  have h₂ : IsClosed (C.base.kernel : Set C.base.zero.space) := isClosed_closure
  obtain ⟨ha,hA⟩ := A.cost
  obtain ⟨hc,hC⟩ := C.cost
  exact D.root_bounds A.base C.base
    (A.base.kernel.mapQ A.base.kernel A.base.zero.op.toLinearMap ha)
    (C.base.kernel.mapQ C.base.kernel C.base.zero.op.toLinearMap hc)
    (fun _ => rfl) (fun _ => rfl) A.odd C.odd A.rest C.rest
    (by positivity) hA.finish hC.finish

theorem Deletion.raw_charges (D : Deletion P M L Q)
    (A : Controlled L r b d) (C : Controlled Q.shift r b d)
    {U V : Block p} (he : Block.SameTrace U V P.even P.odd) :
    RootBound U.op V.op (‖r‖^d) ((‖r‖^d)^b) ∧
    RootBound V.op U.op (‖r‖^d) ((‖r‖^d)^b) :=
  he.both (D.charges A C)

theorem Deletion.model (D : Deletion P M L Q)
    (A : Controlled L r b d) (C : Controlled Q.shift r b d)
    {U V : Block p} (he : Block.SameTrace U V P.even P.odd)
    {T : ℕ → ℤ} (ht : ∀ k, 1 ≤ k → (T k : ℂ_[p]) = U.trace k - V.trace k) :
    Spectrum.Model p (‖r‖^d) ((‖r‖^d)^b) T :=
  he.model ht (D.charges A C)

theorem Deletion.ordered_charges (D : Deletion P M L Q)
    {m k : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (A : Controlled L r (Rank.endpoint n m k) d)
    (C : Controlled Q.shift r (Rank.endpoint n m k) d)
    {U V : Block p} (he : Block.SameTrace U V P.even P.odd) :
    let R := (Real.sqrt p ^ d)^(n-m+3)
    let B := R^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)
    Spectrum.Charge R B U.op V.op ∧ Spectrum.Charge R B V.op U.op := by
  dsimp only
  have hR : ‖r‖^d = (Real.sqrt p ^ d)^(n-m+3) := by
    rw [hr,← pow_mul,← pow_mul,Nat.mul_comm]
  have hr' : 1 ≤ ‖r‖^d := by
    rw [hr]
    exact one_le_pow₀ (one_le_pow₀ (sqrt_base p))
  obtain ⟨hu,hv⟩ := D.raw_charges A C he
  unfold Rank.endpoint at hu hv
  rw [← hR]
  exact ⟨hu.ordered hr',hv.ordered hr'⟩

theorem Deletion.ordered_model (D : Deletion P M L Q)
    {m k : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (A : Controlled L r (Rank.endpoint n m k) d)
    (C : Controlled Q.shift r (Rank.endpoint n m k) d)
    {U V : Block p} (he : Block.SameTrace U V P.even P.odd)
    {T : ℕ → ℤ} (ht : ∀ j, 1 ≤ j → (T j : ℂ_[p]) = U.trace j - V.trace j) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)) T := by
  have hb := D.ordered_charges hr A C he
  exact Block.model U V ht hb.1 hb.2

theorem Deletion.family_model (D : Deletion P M L Q)
    {m k : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (A : Controlled L r (Rank.endpoint n m k) d)
    (C : Controlled Q.shift r (Rank.endpoint n m k) d)
    {I J : Type} [Fintype I] [Fintype J] (U : I → Block p) (V : J → Block p)
    (he : ∀ j, 1 ≤ j →
      (∑ i, (U i).trace j) - (∑ i, (V i).trace j) = P.even.trace j - P.odd.trace j)
    {T : ℕ → ℤ} (ht : ∀ j, 1 ≤ j →
      (T j : ℂ_[p]) = (∑ i, (U i).trace j) - ∑ i, (V i).trace j) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)) T := by
  refine D.ordered_model hr A C (U := Block.pack U) (V := Block.pack V) ?_ ?_
  · intro j hj
    rw [Block.trace_pack U hj,Block.trace_pack V hj]
    exact he j hj
  · intro j hj
    rw [Block.trace_pack U hj,Block.trace_pack V hj]
    exact ht j hj

end PeriodComplex


namespace Block

variable {ι : Type} [Fintype ι] (A B : ι → Block p)
variable (σ : Equiv.Perm ι)
variable (D : ∀ i, (A i).space →ₗ[ℂ_[p]] (B (σ i)).space)

def assemble : total A →ₗ[ℂ_[p]] total B :=
  ∑ i, (push B (σ i)).toLinearMap.comp ((D i).comp (pull A i).toLinearMap)

lemma assemble_apply (x : total A) :
    assemble A B σ D x = ∑ i, push B (σ i) (D i (pull A i x)) := by
  rw [assemble,LinearMap.sum_apply]
  rfl

lemma assemble_push (i : ι) (x : (A i).space) :
    assemble A B σ D (push A i x) = push B (σ i) (D i x) := by
  rw [assemble_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [pull_push]
  · intro j _ hj
    rw [pull_push_other A hj.symm,map_zero,map_zero]

lemma pull_assemble (i : ι) (x : total A) :
    pull B (σ i) (assemble A B σ D x) = D i (pull A i x) := by
  rw [assemble_apply,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact pull_push _ _ _
  · intro j _ hj
    exact pull_push_other B (σ.injective.ne hj) _

lemma assemble_commute (h : ∀ i x, D i ((A i).op x) = (B (σ i)).op (D i x))
    (x : total A) : assemble A B σ D ((pack A).op x) = (pack B).op (assemble A B σ D x) := by
  rw [assemble_apply,assemble_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pull_op,h,op_push]

lemma assemble_zero (C : ι → Block p) (τ : Equiv.Perm ι)
    (E : ∀ j, (B j).space →ₗ[ℂ_[p]] (C (τ j)).space)
    (hz : ∀ i x, E (σ i) (D i x) = 0) (x : total A) :
    assemble B C τ E (assemble A B σ D x) = 0 := by
  rw [assemble_apply A,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [assemble_push,hz,map_zero]

end Block


section CharacterTrace

variable {G J : Type} [Fintype G] [Fintype J]
    {I : Type} {w : I → PosReal}
    {T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}

theorem average_trace (g : G → WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (h : IsNuclear T) :
    nuclearTrace ((average g).comp T) =
      (Fintype.card G : ℂ_[p])⁻¹ * ∑ i, nuclearTrace ((g i).comp T) := by
  have he : (average g).comp T =
      (Fintype.card G : ℂ_[p])⁻¹ • ∑ i, (g i).comp T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,average_apply,smul_apply,sum_apply]
  rw [he,nuclearTrace_smul,trace_sum _ _ (fun _ => h.comp_left _)]

namespace Block

variable (F : J → Block p) (τ : Equiv.Perm J)
    (A : ∀ j, (F j).space →L[ℂ_[p]] (F (τ j)).space) (hn : ∀ j, IsNuclear (A j))

/- A row permutation or its average preserves the individual column
   spaces. Only fixed columns of the full power can enter its trace. -/
theorem fixed_trace (P : total F →L[ℂ_[p]] total F)
    (hp : ∀ j x, ∃ y, P (push F j x) = push F j y)
    {k : ℕ} (hk : 1 ≤ k) :
    nuclearTrace (P.comp ((transport F τ A hn).op ^ k)) =
      ∑ j ∈ univ.filter (fun j => τ^[k] j = j),
        nuclearTrace (((pull F j).comp (P.comp ((transport F τ A hn).op ^ k))).comp
          (push F j)) := by
  let B := transport F τ A hn
  rw [trace_components F _ ((B.nuc.pow hk).comp_left P)]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro j hj hj'
  have hne : τ^[k] j ≠ j := fun he => hj' (mem_filter.mpr ⟨hj,he⟩)
  have he : ((pull F j).comp (P.comp (B.op^k))).comp (push F j) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change pull F j (P (((transport F τ A hn).op^k) (push F j x))) = 0
    obtain ⟨y,hy⟩ := transport_pow F τ A hn k j x
    obtain ⟨z,hz⟩ := hp _ y
    rw [hy,hz,pull_push_other F hne]
  rw [he,nuclearTrace_zero]

end Block
end CharacterTrace

/- A degree is kept on the original ordered space. Its trace uses the
   projected map while the estimates use the original one. -/
structure Projected (p : ℕ) [Fact p.Prime] where
  raw : Block p
  proj : raw.space →L[ℂ_[p]] raw.space
  idem : ∀ x, proj (proj x) = proj x
  comm : ∀ x, proj (raw.op x) = raw.op (proj x)

namespace Projected

abbrev space (A : Projected p) := A.raw.space

abbrev part (A : Projected p) : Block p :=
  ⟨_,_,A.proj.comp A.raw.op,A.raw.nuc.comp_left _⟩

def ofAction {G : Type} [Fintype G] [Group G] (A : Block p)
    (g : G → A.space →L[ℂ_[p]] A.space) (hg : ∀ i j x, g i (g j x) = g (i*j) x)
    (hc : ∀ i x, g i (A.op x) = A.op (g i x)) : Projected p :=
  ⟨A,average g,average_projector hg,average_commute g g A.op.toLinearMap hc⟩

lemma ofAction_ker {G : Type} [Fintype G] [Group G] (A : Block p)
    (g : G → A.space →L[ℂ_[p]] A.space) (hg : ∀ i j x, g i (g j x) = g (i*j) x)
    (hc : ∀ i x, g i (A.op x) = A.op (g i x)) :
    (ofAction A g hg hc).proj.ker = relations g := average_ker hg

lemma intertwine {A B : Projected p} (D : A.space →ₗ[ℂ_[p]] B.space)
    (hD : ∀ x, D (A.raw.op x) = B.raw.op (D x))
    (he : ∀ x, B.proj (D x) = D (A.proj x)) (x : A.space) :
    D (A.part.op x) = B.part.op (D x) := by
  change D (A.proj (A.raw.op x)) = B.proj (B.raw.op (D x))
  rw [← he,hD]

lemma pow {A : Projected p} {k : ℕ} (hk : 1 ≤ k) :
    A.part.op ^ k = A.proj.comp (A.raw.op ^ k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction n with
  | zero => rw [pow_one,pow_one]
  | succ n ih =>
    rw [pow_succ' A.part.op,pow_succ' A.raw.op (n+1),ih]
    apply ContinuousLinearMap.ext
    intro x
    change A.proj (A.raw.op (A.proj _)) = A.proj (A.raw.op _)
    rw [← A.comm,A.idem]

end Projected

/- The indices are pairs of consecutive degrees. For indices 0 to N,
   take σ i = i-1 cyclically and put the outgoing map at zero equal to
   zero. Thus the wraparound has no extra chain group or homology. -/
structure Graded (p : ℕ) [Fact p.Prime] (ι : Type) where
  even : ι → Projected p
  odd : ι → Projected p
  σ : Equiv.Perm ι
  d : ∀ i, (even i).space →ₗ[ℂ_[p]] (odd (σ i)).space
  e : ∀ i, (odd i).space →ₗ[ℂ_[p]] (even i).space
  de : ∀ i y, d i (e i y) = 0
  ed : ∀ i x, e (σ i) (d i x) = 0
  d_op : ∀ i x, d i ((even i).raw.op x) = (odd (σ i)).raw.op (d i x)
  e_op : ∀ i y, e i ((odd i).raw.op y) = (even i).raw.op (e i y)
  d_proj : ∀ i x, (odd (σ i)).proj (d i x) = d i ((even i).proj x)
  e_proj : ∀ i y, (even i).proj (e i y) = e i ((odd i).proj y)

namespace Graded

open Block PeriodComplex
variable {ι : Type} [Fintype ι] (C : Graded p ι)

abbrev E (i : ι) := (C.even i).part
abbrev O (i : ι) := (C.odd i).part
abbrev down := assemble C.E C.O C.σ C.d
abbrev up := assemble C.O C.E (Equiv.refl ι) C.e

abbrev folded : PeriodComplex p where
  even := pack C.E
  odd := pack C.O
  chain := ⟨C.down,C.up,
    assemble_zero C.O C.E (Equiv.refl ι) C.e C.O C.σ C.d C.de,
    assemble_zero C.E C.O C.σ C.d C.E (Equiv.refl ι) C.e C.ed⟩
  even_map := assemble_commute C.E C.O C.σ C.d
    (fun i => Projected.intertwine (A := C.even i) (B := C.odd (C.σ i))
      (C.d i) (C.d_op i) (C.d_proj i))
  odd_map := assemble_commute C.O C.E (Equiv.refl ι) C.e
    (fun i => Projected.intertwine (A := C.odd i) (B := C.even i)
      (C.e i) (C.e_op i) (C.e_proj i))

abbrev evenPiece (i : ι) : Piece C.folded where
  cur := (C.even i).raw
  prev := (C.odd i).raw
  D := C.e i
  Z := (C.d i).ker
  proj := (C.even i).proj
  fixed := (C.even i).idem
  commute := (C.even i).comm
  get := (pull C.E i).toLinearMap
  put := (push C.E i).toLinearMap
  compatible := pull_op C.E i
  cycle x hx := by
    have h := pull_assemble C.E C.O C.σ C.d i x
    change assemble C.E C.O C.σ C.d x = 0 at hx
    rw [hx,map_zero] at h
    exact h.symm
  boundary y := ⟨push C.O i y,assemble_push C.O C.E (Equiv.refl ι) C.e i y⟩

abbrev oddPiece (i : ι) : Piece C.folded.shift where
  cur := (C.odd (C.σ i)).raw
  prev := (C.even i).raw
  D := C.d i
  Z := (C.e (C.σ i)).ker
  proj := (C.odd (C.σ i)).proj
  fixed := (C.odd (C.σ i)).idem
  commute := (C.odd (C.σ i)).comm
  get := (pull C.O (C.σ i)).toLinearMap
  put := (push C.O (C.σ i)).toLinearMap
  compatible := pull_op C.O (C.σ i)
  cycle y hy := by
    have h := pull_assemble C.O C.E (Equiv.refl ι) C.e (C.σ i) y
    change assemble C.O C.E (Equiv.refl ι) C.e y = 0 at hy
    rw [hy,map_zero] at h
    exact h.symm
  boundary x := ⟨push C.E i x,assemble_push C.E C.O C.σ C.d i x⟩

abbrev bottom (o : ι) : Bottom C.folded where
  zero := (C.even o).raw
  one := (C.odd o).raw
  D := C.e o
  chain := C.e_op o
  projector := (C.even o).proj
  above := (C.odd o).proj.toLinearMap
  idempotent := (C.even o).idem
  equivariant := (C.even o).comm
  lift_projector := C.e_proj o
  W := (C.even o).proj.ker
  kill _ hx := hx
  inc := (push C.E o).toLinearMap
  drop := (pull C.E o).toLinearMap
  inc_eq x := (op_push C.E o x).symm
  drop_eq := pull_op C.E o
  boundary := (C.evenPiece o).boundary

def OddShrink (R : ℝ) : Prop :=
  ∀ i, Shrink (C.d i) (C.d i) (C.e (C.σ i)).ker (C.e (C.σ i)).ker
    (C.odd (C.σ i)).raw.op (C.even i).raw.op (1/R)

def EvenShrink (o : ι) (R : ℝ) : Prop :=
  ∀ i, i ≠ o → Shrink (C.e i) (C.e i) (C.d i).ker (C.d i).ker
    (C.even i).raw.op (C.odd i).raw.op (1/R)

theorem odd_killed (hr : 0 < R) (h : C.OddShrink R) : C.folded.shift.Killed R id := by
  refine killed_components C.oddPiece id ?_ fun i => (C.oddPiece i).of_shrink hr (h i)
  intro x
  exact (Equiv.sum_comp C.σ (fun i => push C.O i (pull C.O i x))).trans (expand C.O x)

theorem even_killed (o : ι) (hr : 0 < R) (h : C.EvenShrink o R) :
    C.folded.Killed R (C.bottom o).positive := by
  intro z hz ht x hx hd
  have hi (i : ι) : ∃ y, C.up y =
      if i = o then 0 else push C.E i (pull C.E i x) := by
    by_cases he : i = o
    · exact ⟨0,by rw [ite_eq_left he,map_zero]⟩
    rw [ite_eq_right he]
    exact (C.evenPiece i).of_shrink hr (h i he) z hz ht x hx hd
  choose y hy using hi
  refine ⟨∑ i, y i,?_⟩
  change C.up (∑ i, y i) = x - push C.E o (pull C.E o x)
  rw [map_sum]
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = ∑ i, (C.up (y i) + if i = o then push C.E o (pull C.E o x) else 0) := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
    _ = ∑ i, push C.E i (pull C.E i x) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases he : i = o
      · subst i
        rw [hy,ite_eq_left rfl,ite_eq_left rfl,zero_add]
      · rw [hy,ite_eq_right he,ite_eq_right he,add_zero]
    _ = x := expand C.E _

def controlled (o : ι) (hr : 0 < ‖r‖^d)
    (hc : Carries (C.bottom o).kernel (C.bottom o).kernel (C.even o).raw.op r b d)
    (ho : C.OddShrink (‖r‖^d)) (he : C.EvenShrink o (‖r‖^d)) :
    Controlled C.folded r b d :=
  ⟨C.bottom o,hc,C.odd_killed hr ho,C.even_killed o hr he⟩


def supertrace (j : ℕ) :=
  (∑ i, nuclearTrace ((C.even i).proj.comp ((C.even i).raw.op ^ j))) -
    ∑ i, nuclearTrace ((C.odd i).proj.comp ((C.odd i).raw.op ^ j))

theorem trace_eq {j : ℕ} (hj : 1 ≤ j) :
    C.folded.even.trace j - C.folded.odd.trace j = C.supertrace j := by
  change (pack C.E).trace j - (pack C.O).trace j = _
  rw [trace_pack _ hj,trace_pack _ hj]
  unfold supertrace
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun i _ => ?_
    exact congrArg nuclearTrace (Projected.pow (A := C.even i) hj)
  · refine sum_congr rfl fun i _ => ?_
    exact congrArg nuclearTrace (Projected.pow (A := C.odd i) hj)

variable {ι₁ ι₂ J : Type} [Fintype ι₁] [Fintype ι₂] [Fintype J]
    {L : Graded p ι₁} {H : Graded p ι₂} {τ : Equiv.Perm J}
    {U V : Block p}

theorem raw_charges (j : J) (D : Partition τ C.folded L.folded H.folded.shift)
    (a : Controlled L.folded r b d) (c : Controlled H.folded r b d)
    (he : ∀ k, 1 ≤ k → U.trace k - V.trace k = C.supertrace k) :
    RootBound U.op V.op (‖r‖^d) ((‖r‖^d)^b) ∧
    RootBound V.op U.op (‖r‖^d) ((‖r‖^d)^b) :=
  (D.deletion j).raw_charges a c fun k hk => (he k hk).trans (C.trace_eq hk).symm

theorem ordered_model (j : J) (D : Partition τ C.folded L.folded H.folded.shift)
    {m t : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (a : Controlled L.folded r (Rank.endpoint n m t) d)
    (c : Controlled H.folded r (Rank.endpoint n m t) d)
    {T : ℕ → ℤ} (he : ∀ k, 1 ≤ k → (T k : ℂ_[p]) = C.supertrace k) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) t)) T :=
  (D.deletion j).ordered_model hr a c (U := C.folded.even) (V := C.folded.odd)
    (fun _ _ => rfl) fun k hk => (he k hk).trans (C.trace_eq hk).symm


end Graded

namespace Block

variable {A : Type} [Fintype A]

abbrev positive (F : A → Block p) (w : A → ℕ) :=
  pack (fun i : {i // Even (w i)} => F i.val)

abbrev negative (F : A → Block p) (w : A → ℕ) :=
  pack (fun i : {i // ¬Even (w i)} => F i.val)

theorem signed_trace (F : A → Block p) (w : A → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (positive F w).trace j - (negative F w).trace j =
      ∑ i, (-1:ℂ_[p])^(w i) * (F i).trace j := by
  unfold positive negative
  rw [trace_pack _ hj,trace_pack _ hj]
  let f (i : A) := (-1:ℂ_[p])^(w i) * (F i).trace j
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => Even (w i)) f
  change _ - _ = ∑ i, f i
  rw [← he,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [f,i.property.neg_one_pow,one_mul]
  · refine sum_congr rfl fun i _ => ?_
    have ho : Odd (w i.val) := Nat.not_even_iff_odd.mp i.property
    simp only [f,ho.neg_one_pow,neg_one_mul]

theorem SameTrace.pack_family {U V E O : A → Block p}
    (h : ∀ i, SameTrace (U i) (V i) (E i) (O i)) :
    SameTrace (pack U) (pack V) (pack E) (pack O) := by
  intro j hj
  rw [trace_pack _ hj,trace_pack _ hj,trace_pack _ hj,trace_pack _ hj,
    ← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => h i j hj

end Block


end GpFruit.Nuclear
end
end

/- Scale -/
section
open GammaDwork Equiv Finset GammaProg.RH
open scoped Classical
noncomputable section
namespace GpFruit.Spectrum

variable {p : ℕ} [Fact p.Prime] {R C : ℝ}
variable {I J : Type} {w : I → PosReal} {v : J → PosReal}
variable {U : Operator p w} {V : Operator p v}

lemma mult_smul (U : Operator p w) (c z : ℂ_[p]) :
    mult (c • U) z = mult U (z*c) := by
  have he : Nuclear.roots (c • U) z = Nuclear.roots U (z*c) := by
    ext x
    change Nuclear.Root (c • U) z x ↔ Nuclear.Root U (z*c) x
    rw [Nuclear.Root,Nuclear.Root,smul_smul]
  rw [mult,mult,he]

lemma Charge.smul (h : Charge R C U V) {c : ℂ_[p]} (hc : ‖c‖ = 1) :
    Charge R C (c • U) (c • V) := by
  intro s hs
  have hne : c ≠ 0 := fun e => zero_ne_one (α:=ℝ) (by simpa [e] using hc)
  let f : ℂ_[p] ↪ ℂ_[p] := ⟨fun z => z*c,fun _ _ he => mul_right_cancel₀ hne he⟩
  have hf (z) : ‖(f z)⁻¹‖ = ‖z⁻¹‖ := by
    change ‖(z*c)⁻¹‖ = _
    rw [norm_inv,norm_mul,hc,mul_one,norm_inv]
  have hm : ∀ z ∈ s.map f, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * R := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    rw [hf]
    exact ⟨mul_ne_zero (hs a ha).1 hne,(hs a ha).2⟩
  have he := h (s.map f) hm
  rw [prod_map] at he
  simp only [hf] at he
  simp only [mult_smul]
  exact he

def Echo (p : ℕ) [Fact p.Prime] (R C : ℝ) (T : ℕ → ℂ_[p]) : Prop :=
  ∃ U V : Nuclear.Block p, (∀ j : ℕ, 1 ≤ j → T j = U.trace j - V.trace j) ∧
    Charge R C U.op V.op ∧ Charge R C V.op U.op

variable {T : ℕ → ℂ_[p]}

theorem Echo.negative (h : Echo p R C T) :
    Echo p R C (fun i => -T i) := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  exact ⟨V,U,fun j hj => by simp only [he j hj,neg_sub],hv,hu⟩

theorem Echo.sign (h : Echo p R C T) (b : ℕ) :
    Echo p R C (fun i => (-1:ℂ_[p])^b * T i) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    have he : (fun i => (-1:ℂ_[p])^(b+1) * T i) = (fun i => -((-1:ℂ_[p])^b * T i)) := by
      funext i
      rw [pow_succ,mul_neg_one,neg_mul]
    rw [he]
    exact ih.negative

theorem Echo.scale (h : Echo p R C T) {c : ℂ_[p]} (hc : ‖c‖ = 1) :
    Echo p R C (fun i => c^i * T i) := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  refine ⟨⟨_,_,c • U.op,IsNuclear.smul _ U.nuc⟩,⟨_,_,c • V.op,IsNuclear.smul _ V.nuc⟩,
    ?_,hu.smul hc,hv.smul hc⟩
  intro i hi
  change c^i * T i = nuclearTrace ((c • U.op)^i) - nuclearTrace ((c • V.op)^i)
  rw [he i hi,smul_pow,smul_pow,nuclearTrace_smul,nuclearTrace_smul,mul_sub]
  rfl

theorem Echo.weaken (h : Echo p R C T) {D : ℝ} (hc : C ≤ D) :
    Echo p R D T := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  exact ⟨U,V,he,fun s hs => (hu s hs).trans hc,fun s hs => (hv s hs).trans hc⟩

theorem Echo.congr (h : Echo p R C T) {T' : ℕ → ℂ_[p]} (e : ∀ j, 1 ≤ j → T j = T' j) :
    Echo p R C T' := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  exact ⟨U,V,fun j hj => (e _ hj).symm.trans (he j hj),hu,hv⟩

end GpFruit.Spectrum

end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPSlots
section
-- Adapted from DswStepPerturbedSawinSum/Slots by @xiao-qiu-qiu 10423e4295.


open GammaProg.Word (bag bag_comp bag_card exists_layout reindex)
/- WordSlotsAction -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace GpFruit.Word.Slots

variable {K G X Y Z : Type} [Field K] [Group G]

/- The weight includes the character used in the projection. -/
structure Signed (K G X : Type) [Field K] [Group G] where
  send : G → X → X
  weight : G → X → K
  send_one : ∀ x, send 1 x = x
  send_mul : ∀ g h x, send (g * h) x = send g (send h x)
  weight_one : ∀ x, weight 1 x = 1
  weight_mul : ∀ g h x, weight (g * h) x = weight g (send h x) * weight h x

namespace Signed

variable (D : Signed K G X)

lemma undo (g : G) (x : X) : D.send g⁻¹ (D.send g x) = x := by
  rw [← D.send_mul, inv_mul_cancel, D.send_one]

lemma redo (g : G) (x : X) : D.send g (D.send g⁻¹ x) = x := by
  rw [← D.send_mul, mul_inv_cancel, D.send_one]

def push (g : G) : Module.End K (X → K) where
  toFun f x := D.weight g (D.send g⁻¹ x) * f (D.send g⁻¹ x)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' c _ := funext fun _ => mul_left_comm _ c _

lemma push_at (g : G) (f : X → K) (x : X) :
    D.push g f (D.send g x) = D.weight g x * f x := by
  change D.weight g (D.send g⁻¹ (D.send g x)) * f (D.send g⁻¹ (D.send g x)) = _
  rw [D.undo]

lemma push_single (g : G) (x : X) :
    D.push g (Pi.single x 1) = D.weight g x • Pi.single (D.send g x) 1 := by
  funext y
  obtain ⟨z, rfl⟩ : ∃ z, D.send g z = y := ⟨_, D.redo g y⟩
  rw [D.push_at, Pi.smul_apply, smul_eq_mul]
  by_cases h : z = x
  · subst z
    simp
  have hn : D.send g z ≠ D.send g x := by
    intro he
    apply h
    rw [← D.undo g z, he, D.undo]
  simp [h, hn]

lemma push_mul (g h : G) (f : X → K) : D.push g (D.push h f) = D.push (g * h) f := by
  funext y
  obtain ⟨x, rfl⟩ : ∃ x, D.send (g * h) x = y := ⟨_, D.redo _ y⟩
  rw [D.push_at, D.send_mul, D.push_at, D.push_at, D.weight_mul, mul_assoc]

def component : Submodule K (X → K) :=
  { carrier := {f | ∀ g x, f (D.send g x) = D.weight g x * f x}
    zero_mem' := fun g x => (mul_zero _).symm, add_mem' := by
      intro f h hf hh g x
      exact (congrArg₂ (· + ·) (hf g x) (hh g x)).trans (mul_add _ _ _).symm
    smul_mem' := by
      intro c f hf g x
      change c * f (D.send g x) = D.weight g x * (c * f x)
      rw [hf, mul_left_comm] }

lemma mem_component (f : X → K) : f ∈ D.component ↔ ∀ g, D.push g f = f := by
  constructor
  · intro h g
    funext x
    exact (h g (D.send g⁻¹ x)).symm.trans (congrArg f (D.redo g x))
  · intro h g x
    exact (congrFun (h g).symm (D.send g x)).trans (D.push_at g f x)

section Average
variable [Fintype G]

def project : Module.End K (X → K) :=
  (Fintype.card G : K)⁻¹ • ∑ g, D.push g

lemma project_apply (f : X → K) :
    D.project f = (Fintype.card G : K)⁻¹ • ∑ g, D.push g f := by
  rw [project, LinearMap.smul_apply, LinearMap.sum_apply]

lemma project_mem (f : X → K) : D.project f ∈ D.component := by
  apply (D.mem_component _).mpr
  intro g
  rw [D.project_apply, map_smul, map_sum]
  simp_rw [D.push_mul]
  exact congrArg ((Fintype.card G : K)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft g) (fun h => D.push h f))

variable [CharZero K]

lemma project_fix {f : X → K} (hf : f ∈ D.component) : D.project f = f := by
  have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [D.project_apply]
  simp_rw [(D.mem_component f).mp hf]
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hn]

theorem project_range : LinearMap.range D.project = D.component := by
  ext f
  exact ⟨fun ⟨u, hu⟩ => hu ▸ D.project_mem u, fun hf => ⟨f, D.project_fix hf⟩⟩

lemma project_idempotent : D.project * D.project = D.project :=
  LinearMap.ext fun f => D.project_fix (D.project_mem f)

end Average

def Regular (x : X) := ∀ g, D.send g x = x → D.weight g x = 1

lemma regular_of_ne {f : X → K} (hf : f ∈ D.component) {x : X} (h : f x ≠ 0) :
    D.Regular x := by
  intro g hg
  apply mul_right_cancel₀ h
  rw [← hf g x, hg, one_mul]

lemma Regular.transport {D : Signed K G X} {x : X} (h : D.Regular x)
    {g g' : G} (he : D.send g x = D.send g' x) : D.weight g x = D.weight g' x := by
  have hu : D.send (g'⁻¹ * g) x = x := by rw [D.send_mul, he, D.undo]
  calc
    _ = D.weight (g' * (g'⁻¹ * g)) x := by rw [mul_inv_cancel_left]
    _ = _ := by rw [D.weight_mul, h _ hu, hu, mul_one]

def readAt (r : Y → X) : D.component →ₗ[K] (Y → K) where
  toFun f y := f.val (r y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma readAt_bijective (r : Y → X) (hr : ∀ y, D.Regular (r y))
    (hu : ∀ y z g, D.send g (r y) = r z → y = z)
    (hc : ∀ x, D.Regular x → ∃ y g, D.send g (r y) = x) :
    Function.Bijective (D.readAt r) := by
  constructor
  · intro f g he
    apply Subtype.ext
    funext x
    by_cases hx : D.Regular x
    · obtain ⟨y, a, rfl⟩ := hc x hx
      rw [f.property a, g.property a]
      exact congrArg (D.weight a (r y) * ·) (congrFun he y)
    · have hf : f.val x = 0 := not_not.mp (mt (D.regular_of_ne f.property) hx)
      have hg : g.val x = 0 := not_not.mp (mt (D.regular_of_ne g.property) hx)
      exact hf.trans hg.symm
  · intro f
    let Hit (x : X) := ∃ z : Y × G, D.send z.2 (r z.1) = x
    let u (x : X) := if h : Hit x then D.weight h.choose.2 (r h.choose.1) * f h.choose.1 else 0
    have he (y : Y) (g : G) : u (D.send g (r y)) = D.weight g (r y) * f y := by
      have hh : Hit (D.send g (r y)) := ⟨(y,g),rfl⟩
      dsimp only [u]
      rw [dite_eq_left hh]
      have hp : D.send hh.choose.2 (r hh.choose.1) = D.send g (r y) := hh.choose_spec
      have hq := hu hh.choose.1 y (g⁻¹ * hh.choose.2) (by rw [D.send_mul, hp, D.undo])
      rw [hq] at hp ⊢
      rw [(hr y).transport hp]
    have hf : u ∈ D.component := by
      intro g x
      by_cases h : Hit x
      · obtain ⟨⟨y,a⟩, rfl⟩ := h
        rw [← D.send_mul, he, he, D.weight_mul, mul_assoc]
      · have hn : ¬ Hit (D.send g x) := by
          rintro ⟨⟨y,a⟩, ha⟩
          exact h ⟨(y,g⁻¹*a), by rw [D.send_mul, show D.send a (r y) = _ from ha, D.undo]⟩
        simp [u, hn, h]
    refine ⟨⟨u,hf⟩, funext fun y => ?_⟩
    change u (r y) = f y
    simpa only [D.send_one, D.weight_one, one_mul] using he y 1

theorem rank [Fintype Y] (key : X → Z) (target : Y → Z)
    (ht : Function.Injective target)
    (orbit : ∀ x y, key x = key y ↔ ∃ g, D.send g x = y)
    (hit : ∀ y, ∃ x, key x = target y)
    (reg : ∀ x, D.Regular x ↔ ∃ y, key x = target y) :
    finrank K D.component = Fintype.card Y := by
  choose r hr using hit
  have hb := D.readAt_bijective r (fun y => (reg _).mpr ⟨y, hr y⟩)
    (fun y z g h => ht ((hr y).symm.trans (((orbit _ _).mpr ⟨g,h⟩).trans (hr z))))
    (fun x hx => by
      obtain ⟨y,hy⟩ := (reg x).mp hx
      exact ⟨y, (orbit _ _).mp ((hr y).trans hy.symm)⟩)
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq, Module.finrank_fintype_fun_eq_card]

end Signed
end GpFruit.Word.Slots
end
end

/- WordSlotsBags -/
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace GpFruit.Word.Slots

variable {I C D : Type}

def high : C ⊕ D → Prop
  | .inl _ => False
  | .inr _ => True

def shift (x : C ⊕ D) : ℕ := if high x then 1 else 0

def lowPart (s : Multiset (C ⊕ D)) := s.filterMap (Sum.elim some (fun _ => none))

def highPart (s : Multiset (C ⊕ D)) := s.filterMap (Sum.elim (fun _ => none) some)

lemma join_parts (s : Multiset (C ⊕ D)) : (lowPart s).disjSum (highPart s) = s := by
  unfold lowPart highPart Multiset.disjSum
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    cases x with
    | inl c =>
      rw [Multiset.filterMap_cons_some (Sum.elim some (fun _ => none)) (.inl c) s (b := c) rfl,
        Multiset.filterMap_cons_none (f := Sum.elim (fun _ => none) some) (.inl c) s rfl,
        Multiset.map_cons, Multiset.cons_add, ih]
    | inr d =>
      rw [Multiset.filterMap_cons_none (f := Sum.elim some (fun _ => none)) (.inr d) s rfl,
        Multiset.filterMap_cons_some (Sum.elim (fun _ => none) some) (.inr d) s (b := d) rfl,
        Multiset.map_cons, Multiset.add_cons, ih]

private lemma filter_none (s : Multiset C) :
    s.filterMap (fun _ => (none : Option D)) = 0 := by
  induction s using Multiset.induction with
  | empty => rfl
  | cons x s ih => rw [Multiset.filterMap_cons_none (f := fun _ => (none : Option D)) x s rfl, ih]

lemma low_join (s : Multiset C) (t : Multiset D) : lowPart (s.disjSum t) = s := by
  rw [lowPart, Multiset.disjSum, Multiset.filterMap_add, Multiset.filterMap_map,
    Multiset.filterMap_map]
  change s.filterMap some + t.filterMap (fun _ => (none : Option C)) = _
  rw [Multiset.filterMap_some, filter_none, add_zero]

lemma high_join (s : Multiset C) (t : Multiset D) : highPart (s.disjSum t) = t := by
  rw [highPart, Multiset.disjSum, Multiset.filterMap_add, Multiset.filterMap_map,
    Multiset.filterMap_map]
  change s.filterMap (fun _ => (none : Option D)) + t.filterMap some = _
  rw [filter_none, Multiset.filterMap_some, zero_add]

lemma join_inj {u s : Multiset C} {v t : Multiset D} (h : u.disjSum v = s.disjSum t) :
    u = s ∧ v = t := by
  exact ⟨by simpa only [low_join] using congrArg lowPart h,
    by simpa only [high_join] using congrArg highPart h⟩

def Separate (x : I → C ⊕ D) (P : C ⊕ D → Prop) :=
  ∀ i j, x i = x j → P (x i) → i = j

variable [Fintype I]

private lemma separate_iff (x : I → C ⊕ D) (P : C ⊕ D → Prop) :
    Separate x P ↔ (((univ.filter fun i => P (x i)).val).map x).Nodup := by
  rw [Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
  constructor
  · exact fun h i hi j _ he => h i j he (mem_filter.mp hi).2
  · intro h i j he hp
    exact h i (mem_filter.mpr ⟨mem_univ _, hp⟩) j
      (mem_filter.mpr ⟨mem_univ _, by rw [← he]; exact hp⟩) he

lemma low_nodup (x : I → C ⊕ D) :
    (lowPart (bag x)).Nodup ↔ Separate x (fun z => ¬ high z) := by
  rw [separate_iff, ← Multiset.nodup_map_iff_of_injective
    (f := (Sum.inl : C → C ⊕ D)) Sum.inl_injective]
  have he : (lowPart (bag x)).map (Sum.inl : C → C ⊕ D) =
      ((univ.filter fun i => ¬ high (x i)).val).map x := by
    rw [lowPart, bag, Multiset.map_filterMap, Multiset.filterMap_map, Finset.filter_val,
      Multiset.map_filter_eq_filterMap]
    refine congrArg (fun f : I → Option (C ⊕ D) => univ.val.filterMap f) ?_
    funext i
    simp only [Function.comp_apply]
    cases x i <;> simp [high]
  rw [he]
  congr! 6

lemma high_map (x : I → C ⊕ D) :
    (highPart (bag x)).map (Sum.inr : D → C ⊕ D) =
      ((univ.filter fun i => high (x i)).val).map x := by
  rw [highPart, bag, Multiset.map_filterMap, Multiset.filterMap_map, Finset.filter_val,
    Multiset.map_filter_eq_filterMap]
  refine congrArg (fun f : I → Option (C ⊕ D) => univ.val.filterMap f) ?_
  funext i
  simp only [Function.comp_apply]
  cases x i <;> simp [high]

lemma high_nodup (x : I → C ⊕ D) :
    (highPart (bag x)).Nodup ↔ Separate x high := by
  rw [separate_iff, ← Multiset.nodup_map_iff_of_injective
    (f := (Sum.inr : D → C ⊕ D)) Sum.inr_injective, high_map]

lemma high_count (x : I → C ⊕ D) : (highPart (bag x)).card = ∑ i, shift (x i) := by
  have he := congrArg Multiset.card (high_map x)
  rw [Multiset.card_map, Multiset.card_map] at he
  unfold shift
  rw [he, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rfl

def clean (R : Prop) (x : I → C ⊕ D) :=
  Separate x (fun z => ¬ (R ∧ high z))

lemma clean_iff (R : Prop) (x : I → C ⊕ D) :
    clean R x ↔ (lowPart (bag x)).Nodup ∧ (¬ R → (highPart (bag x)).Nodup) := by
  rw [low_nodup, high_nodup]
  constructor
  · exact fun h => ⟨fun i j e hn => h i j e (fun v => hn v.2),
      fun hn i j e _ => h i j e (fun v => hn v.1)⟩
  · rintro ⟨hl,hh⟩ i j he hn
    by_cases h : high (x i)
    · exact hh (fun v => hn ⟨v,h⟩) i j he h
    · exact hl i j he h

lemma other_iff (R : Prop) (x : I → C ⊕ D) :
    Separate x (fun z => R ∧ high z) ↔ (R → (highPart (bag x)).Nodup) := by
  rw [high_nodup]
  exact ⟨fun h r i j e ht => h i j e ⟨r,ht⟩, fun h i j e ht => h ht.1 i j e ht.2⟩

section Labels

variable {L P : Type} {d k h : ℕ} {R : Prop} {accept : ℕ → Prop}

abbrev Batch (E : Type) (n : ℕ) (q : Prop) := {s : Sym E n // q → s.val.Nodup}

lemma batch_card (E : Type) [Fintype E] (n : ℕ) (q : Prop) [Fintype (Batch E n q)] :
    Fintype.card (Batch E n q) =
      if q then (Fintype.card E).choose n else Nat.multichoose (Fintype.card E) n := by
  by_cases hq : q
  · let e : Batch E n q ≃ ↥(powersetCard n (univ : Finset E)) :=
      { toFun := fun s => ⟨⟨s.val.val, s.property hq⟩, mem_powersetCard.mpr
          ⟨subset_univ _, s.val.property⟩⟩
        invFun := fun t => ⟨⟨t.val.val, (mem_powersetCard.mp t.property).2⟩,
          fun _ => t.val.nodup⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [ite_eq_left hq, Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ]
  · let e : Batch E n q ≃ Sym E n :=
      { toFun := Subtype.val
        invFun := fun s => ⟨s, fun h => (hq h).elim⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [ite_eq_right hq, Fintype.card_congr e, Sym.card_sym_eq_multichoose]

abbrev Shape (n : ℕ) := ↥(antidiagonal n)

abbrev Cell (L C D P : Type) (R : Prop) (accept : ℕ → Prop) (h : ℕ) (u v : ℕ × ℕ) :=
  L × Batch C u.1 True × Batch D u.2 (¬ R) × Sym C v.1 × Batch D v.2 R ×
    Sym P (h - (u.2 + v.2)) × {_z : Unit // u.2 + v.2 ≤ h ∧ accept (u.2 + v.2)}

abbrev Labels (L C D P : Type) (R : Prop) (accept : ℕ → Prop) (d k h : ℕ) :=
  Σ u : Shape d, Σ v : Shape k, Cell L C D P R accept h u.val v.val

abbrev Key (L C D P : Type) :=
  L × Multiset (C ⊕ D) × Multiset (C ⊕ D) × (P →₀ ℕ)

def target (z : Labels L C D P R accept d k h) : Key L C D P :=
  let ⟨u,v,l,s,t,a,b,m,_⟩ := z
  (l, s.val.val.disjSum t.val.val, a.val.disjSum b.val.val,
    (Rank.Line.exponent P (h - (u.val.2 + v.val.2)) m).val)

lemma target_injective :
    Function.Injective (target (L := L) (C := C) (D := D) (P := P)
      (R := R) (accept := accept) (d := d) (k := k) (h := h)) := by
  rintro ⟨u,v,l,s,t,a,b,m,e⟩ ⟨u',v',l',s',t',a',b',m',e'⟩ he
  simp only [target, Prod.mk.injEq] at he
  obtain ⟨rfl, hs, ha, hm⟩ := he
  obtain ⟨hs, ht⟩ := join_inj hs
  obtain ⟨ha, hb⟩ := join_inj ha
  have hu : u = u' := Subtype.ext (Prod.ext
    (s.val.property.symm.trans ((congrArg Multiset.card hs).trans s'.val.property))
    (t.val.property.symm.trans ((congrArg Multiset.card ht).trans t'.val.property)))
  have hv : v = v' := Subtype.ext (Prod.ext
    (a.property.symm.trans ((congrArg Multiset.card ha).trans a'.property))
    (b.val.property.symm.trans ((congrArg Multiset.card hb).trans b'.val.property)))
  subst u' v'
  have hm' := (Rank.Line.exponent P (h - (u.val.2 + v.val.2))).injective
    (show Rank.Line.exponent P _ m = Rank.Line.exponent P _ m' from Subtype.ext hm)
  have hs' : s = s' := Subtype.ext (Subtype.ext hs)
  have ht' : t = t' := Subtype.ext (Subtype.ext ht)
  have ha' : a = a' := Subtype.ext ha
  have hb' : b = b' := Subtype.ext (Subtype.ext hb)
  subst s' t' a' b' m'
  rw [Subsingleton.elim e e']

lemma accept_card (q : Prop) [Fintype {_z : Unit // q}] :
    Fintype.card {_z : Unit // q} = if q then 1 else 0 := by
  by_cases h : q
  · rw [ite_eq_left h]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨(),h⟩,fun _ => Subsingleton.elim _ _⟩
  · rw [ite_eq_right h]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun z => h z.property⟩

lemma cell_card (L C D P : Type) [Fintype L] [Fintype C] [Fintype D] [Fintype P]
    (R : Prop) (accept : ℕ → Prop) (h : ℕ) (u v : ℕ × ℕ) :
    Fintype.card (Cell L C D P R accept h u v) =
      if u.2 + v.2 ≤ h ∧ accept (u.2 + v.2) then
        Fintype.card L * (((Fintype.card C).choose u.1 *
          (if R then Nat.multichoose (Fintype.card D) u.2 else (Fintype.card D).choose u.2)) *
          (Nat.multichoose (Fintype.card C) v.1 *
          (if R then (Fintype.card D).choose v.2 else Nat.multichoose (Fintype.card D) v.2))) *
          Nat.multichoose (Fintype.card P) (h - (u.2+v.2))
      else 0 := by
  simp only [Cell, Fintype.card_prod, batch_card, Sym.card_sym_eq_multichoose, accept_card,
    ite_true, ite_not]
  split_ifs <;> ring

end Labels
end GpFruit.Word.Slots
end
end

/- WordSlotsPlace -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Word.Slots

variable {d k h : ℕ} {A L C D E P : Type} {accept : ℕ → Prop}

abbrev Rows (d k : ℕ) := Perm (Fin d) × Perm (Fin k)

def perm (e : A ≃ Fin d ⊕ Fin k) (g : Rows d k) : Perm A :=
  (e.trans (Equiv.sumCongr g.1 g.2)).trans e.symm

lemma perm_left (e : A ≃ Fin d ⊕ Fin k) (g : Rows d k) (i : Fin d) :
    perm e g (e.symm (.inl i)) = e.symm (.inl (g.1 i)) := by
  simp [perm]

lemma perm_right (e : A ≃ Fin d ⊕ Fin k) (g : Rows d k) (i : Fin k) :
    perm e g (e.symm (.inr i)) = e.symm (.inr (g.2 i)) := by
  simp [perm]

lemma perm_one (e : A ≃ Fin d ⊕ Fin k) : perm e 1 = 1 := by
  ext i
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  cases j <;> simp [perm]

lemma perm_mul (e : A ≃ Fin d ⊕ Fin k) (g u : Rows d k) :
    perm e (g * u) = perm e g * perm e u := by
  ext i
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  cases j <;> simp [perm]

variable [Fintype A]

def degree (c : E ≃ C ⊕ D) (w : A → E) := ∑ i, shift (c (w i))

structure Place (A L P : Type) [Fintype A] (c : E ≃ C ⊕ D) (h : ℕ) (accept : ℕ → Prop) where
  layer : L
  letter : A → E
  v : P →₀ ℕ
  height : degree c letter + v.degree = h
  level : accept (degree c letter)

variable {c : E ≃ C ⊕ D}

lemma Place.ext {x y : Place A L P c h accept}
    (hl : x.layer = y.layer) (hw : x.letter = y.letter) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  simp_all

instance finitePlaces [Fintype L] [Fintype E] [Fintype P] :
    Fintype (Place A L P c h accept) := by
  let f (x : Place A L P c h accept) : L × (A → E) × (Σ n : Fin (h+1), Sym P n.val) :=
    (x.layer, x.letter, ⟨⟨x.v.degree, by have := x.height; omega⟩,
      (Rank.Line.exponent P x.v.degree).symm ⟨x.v,rfl⟩⟩)
  let get (z : Σ n : Fin (h+1), Sym P n.val) := (Rank.Line.exponent P z.1.val z.2).val
  refine Fintype.ofInjective f fun x y he => ?_
  simp only [f, Prod.mk.injEq] at he
  refine Place.ext he.1 he.2.1 ?_
  simpa only [get, Equiv.apply_symm_apply] using congrArg get he.2.2

def rename (π : Perm A) (x : Place A L P c h accept) : Place A L P c h accept :=
  let he : degree c (x.letter ∘ π.symm) = degree c x.letter :=
    Equiv.sum_comp π.symm (fun i => shift (c (x.letter i)))
  ⟨x.layer, x.letter ∘ π.symm, x.v, by rw [he]; exact x.height, by rw [he]; exact x.level⟩

lemma rename_at (π : Perm A) (x : Place A L P c h accept) (i : A) :
    (rename π x).letter (π i) = x.letter i := by simp [rename]

lemma rename_one (x : Place A L P c h accept) : rename 1 x = x := rfl

lemma rename_mul (π ρ : Perm A) (x : Place A L P c h accept) :
    rename (π * ρ) x = rename π (rename ρ x) := rfl

variable (e : A ≃ Fin d ⊕ Fin k)

def left (c : E ≃ C ⊕ D) (w : A → E) (i : Fin d) := c (w (e.symm (.inl i)))
def right (c : E ≃ C ⊕ D) (w : A → E) (i : Fin k) := c (w (e.symm (.inr i)))

lemma degree_parts (w : A → E) :
    degree c w = (highPart (bag (left e c w))).card + (highPart (bag (right e c w))).card := by
  rw [degree, ← Equiv.sum_comp e.symm (fun i => shift (c (w i))),
    Fintype.sum_sum_type, high_count, high_count]
  rfl

def key (x : Place A L P c h accept) : Key L C D P :=
  (x.layer, bag (left e c x.letter), bag (right e c x.letter), x.v)

lemma rename_iff (g : Rows d k) (x y : Place A L P c h accept) :
    rename (perm e g) x = y ↔ x.layer = y.layer ∧
      (∀ i, left e c y.letter (g.1 i) = left e c x.letter i) ∧
      (∀ i, right e c y.letter (g.2 i) = right e c x.letter i) ∧ x.v = y.v := by
  constructor
  · rintro rfl
    refine ⟨rfl, fun i => ?_, fun i => ?_, rfl⟩
    · rw [left, ← perm_left, rename_at, left]
    · rw [right, ← perm_right, rename_at, right]
  rintro ⟨hl,hx,hy,hv⟩
  refine Place.ext hl ?_ hv
  funext i
  obtain ⟨j,rfl⟩ := (perm e g).surjective i
  rw [rename_at]
  obtain ⟨z,rfl⟩ := e.symm.surjective j
  cases z with
  | inl z =>
    rw [perm_left]
    exact c.injective (hx z).symm
  | inr z =>
    rw [perm_right]
    exact c.injective (hy z).symm

lemma key_iff (x y : Place A L P c h accept) :
    key e x = key e y ↔ ∃ g, rename (perm e g) x = y := by
  simp only [key, Prod.mk.injEq]
  constructor
  · rintro ⟨hl,hx,hy,hv⟩
    obtain ⟨π,hπ⟩ := reindex hx
    obtain ⟨ρ,hρ⟩ := reindex hy
    exact ⟨(π,ρ), (rename_iff e _ _ _).mpr ⟨hl,hπ,hρ,hv⟩⟩
  · rintro ⟨g,hg⟩
    obtain ⟨hl,hx,hy,hv⟩ := (rename_iff e g x y).mp hg
    refine ⟨hl, ?_, ?_, hv⟩
    · rw [← bag_comp (left e c y.letter) g.1, show left e c y.letter ∘ g.1 = _ from funext hx]
    · rw [← bag_comp (right e c y.letter) g.2, show right e c y.letter ∘ g.2 = _ from funext hy]

def Good (R : Prop) (x : Place A L P c h accept) :=
  clean R (left e c x.letter) ∧ Separate (right e c x.letter) (fun z => R ∧ high z)

lemma target_hit (R : Prop) (c : E ≃ C ⊕ D) (y : Labels L C D P R accept d k h) :
    ∃ x : Place A L P c h accept, key e x = target y := by
  obtain ⟨u,v,l,s,t,a,b,m,z⟩ := y
  have hs : (s.val.val.disjSum t.val.val).card = Fintype.card (Fin d) := by
    rw [Multiset.card_disjSum, s.val.property, t.val.property, Fintype.card_fin]
    exact mem_antidiagonal.mp u.property
  have ha : (a.val.disjSum b.val.val).card = Fintype.card (Fin k) := by
    rw [Multiset.card_disjSum, a.property, b.val.property, Fintype.card_fin]
    exact mem_antidiagonal.mp v.property
  obtain ⟨x,hx⟩ := exists_layout _ hs
  obtain ⟨y,hy⟩ := exists_layout _ ha
  let w (i : A) := c.symm (Sum.elim x y (e i))
  have h1 : left e c w = x := by funext i; simp [left, w]
  have h2 : right e c w = y := by funext i; simp [right, w]
  have hw : degree c w = u.val.2 + v.val.2 := by
    rw [degree_parts e, h1, h2, hx, hy, high_join, high_join, t.val.property, b.val.property]
  let n := Rank.Line.exponent P _ m
  refine ⟨⟨l,w,n.val,?_,?_⟩,?_⟩
  · rw [hw, n.property, Nat.add_sub_of_le z.property.1]
  · rw [hw]
    exact z.property.2
  · simp only [key, target, h1, h2, hx, hy, n]

lemma good_iff_target (R : Prop) (x : Place A L P c h accept) :
    Good e R x ↔ ∃ y : Labels L C D P R accept d k h, key e x = target y := by
  rw [Good, clean_iff, other_iff]
  constructor
  · rintro ⟨⟨hl,hh⟩,hv⟩
    let X := bag (left e c x.letter)
    let Y := bag (right e c x.letter)
    let u : Shape d := ⟨((lowPart X).card, (highPart X).card), mem_antidiagonal.mpr (by
      change (lowPart X).card + (highPart X).card = d
      rw [← Multiset.card_disjSum, join_parts, bag_card, Fintype.card_fin])⟩
    let v : Shape k := ⟨((lowPart Y).card, (highPart Y).card), mem_antidiagonal.mpr (by
      change (lowPart Y).card + (highPart Y).card = k
      rw [← Multiset.card_disjSum, join_parts, bag_card, Fintype.card_fin])⟩
    have hx : degree c x.letter = u.val.2 + v.val.2 := degree_parts e _
    have hz : u.val.2 + v.val.2 + x.v.degree = h := hx ▸ x.height
    let p : {p : P →₀ ℕ // p.degree = h - (u.val.2 + v.val.2)} := ⟨x.v, by omega⟩
    refine ⟨⟨u,v,x.layer,⟨⟨lowPart X,rfl⟩,fun _ => hl⟩,⟨⟨highPart X,rfl⟩,hh⟩,
      ⟨lowPart Y,rfl⟩,⟨⟨highPart Y,rfl⟩,hv⟩,(Rank.Line.exponent P _).symm p,
      ⟨(), by omega, by rw [← hx]; exact x.level⟩⟩, ?_⟩
    simp only [key, target, join_parts, Equiv.apply_symm_apply, X, Y, p]
  · rintro ⟨⟨u,v,l,s,t,a,b,m,z⟩, he⟩
    simp only [key, target, Prod.mk.injEq] at he
    rw [he.2.1, he.2.2.1, low_join, high_join, high_join]
    exact ⟨⟨s.property trivial,t.property⟩,b.property⟩

end GpFruit.Word.Slots
end
end

/- WordSlotsSign -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace GpFruit.Word.Slots

variable {d k h : ℕ} {A L C D E P K : Type} [Fintype A] [LinearOrder A]
variable [Field K] {c : E ≃ C ⊕ D} {accept : ℕ → Prop}

def marks (R : Prop) (x : Place A L P c h accept) :=
  univ.filter fun i => R ∧ high (c (x.letter i))

omit [LinearOrder A] in
lemma marks_at (R : Prop) (x : Place A L P c h accept) (i : A) :
    i ∈ marks R x ↔ R ∧ high (c (x.letter i)) := by simp [marks]

omit [LinearOrder A] in
lemma marks_rename (R : Prop) (x : Place A L P c h accept) (π : Perm A) :
    marks R (rename π x) = Digits.send π (marks R x) := by
  ext i
  obtain ⟨j,rfl⟩ := π.surjective i
  rw [Digits.mem_send, marks_at, marks_at, rename_at]

def char (K : Type) [Field K] (g : Rows d k) : K := ((Perm.sign g.1 : ℤ) : K)

variable (e : A ≃ Fin d ⊕ Fin k)

def action (K : Type) [Field K] (e : A ≃ Fin d ⊕ Fin k) (R : Prop) :
    Signed K (Rows d k) (Place A L P c h accept) where
  send g x := rename (perm e g) x
  weight g x := char K g * GpFruit.Silent.Tate.twist K (perm e g) (marks R x)
  send_one x := by rw [perm_one, rename_one]
  send_mul g u x := by rw [perm_mul, rename_mul]
  weight_one x := by simp [char, perm_one, Digits.twist_one]
  weight_mul g u x := by
    rw [perm_mul, Digits.twist_mul, marks_rename]
    simp only [char, Prod.fst_mul, Perm.sign_mul, Units.val_mul, Int.cast_mul]
    ac_rfl

lemma perm_sign (g : Rows d k) :
    Perm.sign (perm e g) = Perm.sign g.1 * Perm.sign g.2 := by
  rw [← Perm.sign_sumCongr]
  exact Perm.sign_eq_sign_of_equiv _ _ e (fun i => e.apply_symm_apply _)

lemma twist_cut (K : Type) [Field K] (π ρ : Perm A) (s : Finset A)
    (hs : ∀ i, π i ∈ s ↔ i ∈ s)
    (he : ∀ i, (if i ∈ s then π i else i) = ρ i) :
    GpFruit.Silent.Tate.twist K π s = ((Perm.sign ρ : ℤ) : K) := by
  let u := π.subtypePerm (p := fun i => i ∈ s) hs
  have h : Perm.ofSubtype u = ρ := by
    ext i
    rw [← he]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      exact Perm.ofSubtype_subtypePerm_of_mem hs hi
    · rw [ite_eq_right hi]
      exact Perm.ofSubtype_subtypePerm_of_not_mem hs hi
  rw [← h, Perm.sign_ofSubtype]
  exact (GpFruit.Silent.Tate.koszul_twist (R := K) π ⟨s, hs⟩).symm

lemma action_cut (R : Prop) (x : Place A L P c h accept) (g u : Rows d k)
    (hs : rename (perm e g) x = x)
    (hl : ∀ i, (if R ∧ high (left e c x.letter i) then g.1 i else i) = u.1 i)
    (hr : ∀ i, (if R ∧ high (right e c x.letter i) then g.2 i else i) = u.2 i) :
    (action K e R).weight g x = char K g * char K u * ((Perm.sign u.2 : ℤ) : K) := by
  have hm : ∀ i, perm e g i ∈ marks R x ↔ i ∈ marks R x := by
    apply (Digits.send_fixed _ _).mp
    rw [← marks_rename, hs]
  have he (i : A) :
      (if i ∈ marks R x then perm e g i else i) = perm e u i := by
    obtain ⟨z,rfl⟩ := e.symm.surjective i
    cases z with
    | inl j =>
      rw [perm_left, perm_left, ← hl]
      by_cases h : R ∧ high (left e c x.letter j)
      · rw [ite_eq_left ((marks_at _ _ _).mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt (marks_at _ _ _).mp h), ite_eq_right h]
    | inr j =>
      rw [perm_right, perm_right, ← hr]
      by_cases h : R ∧ high (right e c x.letter j)
      · rw [ite_eq_left ((marks_at _ _ _).mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt (marks_at _ _ _).mp h), ite_eq_right h]
  change char K g * GpFruit.Silent.Tate.twist K _ _ = _
  rw [twist_cut K _ _ _ hm he, perm_sign, Units.val_mul, Int.cast_mul, ← mul_assoc]
  rfl

private lemma swap_equal {I W : Type} [DecidableEq I] {f : I → W} {i j : I}
    (h : f i = f j) (a : I) : f (swap i j a) = f a := by
  by_cases hi : a = i
  · rw [hi, swap_apply_left, h]
  by_cases hj : a = j
  · rw [hj, swap_apply_right, h]
  rw [swap_apply_of_ne_of_ne hi hj]

private lemma swap_else {I W : Type} [DecidableEq I] {f : I → W} {i j : I}
    (h : f i = f j) (a : I) (hn : f a ≠ f i) : swap i j a = a := by
  exact swap_apply_of_ne_of_ne (fun e => hn (congrArg f e))
    (fun e => hn ((congrArg f e).trans h.symm))

lemma char_sq (K : Type) [Field K] (g : Rows d k) : char K g * char K g = 1 := by
  unfold char
  rcases Int.units_eq_one_or (Perm.sign g.1) with h|h <;> simp [h]

lemma regular_of_good (K : Type) [Field K] {R : Prop} {x : Place A L P c h accept}
    (H : Good e R x) : (action K e R).Regular x := by
  intro g hg
  obtain ⟨_,hl,hr,_⟩ := (rename_iff e g x x).mp hg
  have he := action_cut (K := K) e R x g (g.1,1) hg (fun i => by
    split
    · rfl
    · rename_i hn
      exact H.1 i (g.1 i) (hl i).symm hn) (fun i => by
    split
    · rename_i h
      exact (H.2 i (g.2 i) (hr i).symm h).symm
    · rfl)
  rw [he]
  change char K g * char K g * ((Perm.sign (1 : Perm (Fin k)) : ℤ) : K) = 1
  rw [char_sq]
  simp

variable [CharZero K]

lemma good_of_regular {R : Prop} {x : Place A L P c h accept}
    (H : (action K e R).Regular x) : Good e R x := by
  constructor
  · intro i j hij hn
    by_contra hne
    let g : Rows d k := (swap i j, 1)
    have hg : rename (perm e g) x = x := (rename_iff e g x x).mpr
      ⟨rfl, swap_equal hij, fun _ => rfl, rfl⟩
    have he := action_cut (K := K) e R x g 1 hg (fun l => by
      split
      · rename_i hl
        exact swap_else hij l (fun h => hn (h ▸ hl))
      · rfl) (fun _ => by split <;> rfl)
    have hw := H g hg
    rw [he] at hw
    norm_num [g, char, Perm.sign_swap hne] at hw
  · intro i j hij hm
    by_contra hne
    let g : Rows d k := (1, swap i j)
    have hg : rename (perm e g) x = x := (rename_iff e g x x).mpr
      ⟨rfl, fun _ => rfl, swap_equal hij, rfl⟩
    have he := action_cut (K := K) e R x g g hg (fun _ => by split <;> rfl) (fun l => by
      split
      · rfl
      · rename_i hl
        exact (swap_else hij l (fun h => hl (h.symm ▸ hm))).symm)
    have hw := H g hg
    rw [he] at hw
    norm_num [g, char, Perm.sign_swap hne] at hw

theorem component_rank (K : Type) [Field K] [CharZero K] [Fintype C] [Fintype D]
    [Fintype L] [Fintype P] (R : Prop) (accept : ℕ → Prop) (c : E ≃ C ⊕ D) (h : ℕ) :
    finrank K ((action K e R : Signed K _ (Place A L P c h accept)).component) =
      Fintype.card (Labels L C D P R accept d k h) := by
  refine Signed.rank _ (key e) target target_injective (key_iff e) (target_hit e R c) ?_
  intro x
  exact (Iff.intro (good_of_regular e) (regular_of_good e K)).trans (good_iff_target e R x)

end GpFruit.Word.Slots
end
end

/- WordSlotsCount -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace GpFruit.Word.Slots

variable {d k r a h t : ℕ} {A L C D E P B : Type}
variable [Fintype A] [LinearOrder A] (K : Type) [Field K] [CharZero K]

lemma count (e : A ≃ Fin d ⊕ Fin k) [Fintype L] [Fintype C] [Fintype D] [Fintype P]
    (c : E ≃ C ⊕ D) (R : Prop) (accept : ℕ → Prop) (h : ℕ) :
    finrank K ((action K e R : Signed K _ (Place A L P c h accept)).component) =
      ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal k,
      if u.2 + v.2 ≤ h ∧ accept (u.2 + v.2) then
        Fintype.card L * (((Fintype.card C).choose u.1 *
          (if R then Nat.multichoose (Fintype.card D) u.2 else (Fintype.card D).choose u.2)) *
          (Nat.multichoose (Fintype.card C) v.1 *
          (if R then (Fintype.card D).choose v.2 else Nat.multichoose (Fintype.card D) v.2))) *
          Nat.multichoose (Fintype.card P) (h - (u.2+v.2))
      else 0 := by
  rw [component_rank]
  simp only [Labels, Fintype.card_sigma]
  rw [← Finset.sum_coe_sort (antidiagonal d)]
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_coe_sort (antidiagonal k)]
  exact sum_congr rfl fun v _ => cell_card L C D P R accept h u.val v.val

variable [Fintype B]

abbrev Layers (j : Option B) (t : ℕ) := ↥(powersetCard t (univ.erase j))

lemma layers_card (j : Option B) (t : ℕ) :
    Fintype.card (Layers j t) = (Fintype.card B).choose t := by
  change Fintype.card ↥(powersetCard t (univ.erase j)) = _
  rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ j),
    card_univ, Fintype.card_option, Nat.add_sub_cancel]

lemma layer_spec {j : Option B} (I : Layers j t) : j ∉ I.val ∧ I.val.card = t := by
  obtain ⟨hi, hc⟩ := mem_powersetCard.mp I.property
  exact ⟨fun h => notMem_erase j _ (hi h), hc⟩

abbrev Free (A : Type) [Fintype A] (j : Option B) (c : E ≃ C ⊕ D) (h t : ℕ) :=
  Place A (Layers j t) (Option B) c h (fun _ => True)

def freeAction (e : A ≃ Fin d ⊕ Fin k) (j : Option B) (c : E ≃ C ⊕ D) (h t : ℕ) :
    Signed K (Rows d k) (Free A j c h t) := action K e False

omit [CharZero K] in
lemma free_single (e : A ≃ Fin d ⊕ Fin k) (j : Option B) (c : E ≃ C ⊕ D)
    (x : Free A j c h t) (g : Rows d k) :
    (freeAction K e j c h t).push g (Pi.single x 1) =
      char K g • Pi.single (rename (perm e g) x) 1 := by
  rw [Signed.push_single]
  have hm : marks False x = ∅ := by ext i; simp [marks_at]
  change (char K g * GpFruit.Silent.Tate.twist K _ (marks False x)) •
    Pi.single (rename (perm e g) x) (1 : K) = _
  simp [hm, GpFruit.Silent.Tate.twist]

theorem free_rank [Fintype C] [Fintype D] (e : A ≃ Fin d ⊕ Fin (r-d))
    (j : Option B) (c : E ≃ C ⊕ D) (ht : 0 < t + a)
    (hc : Fintype.card C = Fintype.card B + 1 - (t+a))
    (hd : Fintype.card D = t+a-1) (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d a h t =
      (finrank K (freeAction K e j c h t).component : ℤ) := by
  rw [freeAction, count, Rank.layerTerm_cells, Nat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [Rank.layerCell, Rank.wedgeMultiplicity, Rank.symMultiplicity, layers_card,
    Fintype.card_option, hc, hd, ite_eq_right ht.ne', one_mul, and_true, ite_false]

def split (w : E → ℕ) : E ≃ {x // w x = 0} ⊕ {x // w x ≠ 0} :=
  (Equiv.sumCompl (fun x => w x = 0)).symm

lemma shift_split (w : E → ℕ) (hw : ∀ x, w x ≤ 1) (x : E) : shift (split w x) = w x := by
  by_cases hx : w x = 0
  · rw [split, Equiv.sumCompl_symm_apply_of_pos (p := fun z => w z = 0) hx]
    simp [shift, high, hx]
  rw [split, Equiv.sumCompl_symm_apply_of_neg (p := fun z => w z = 0) hx]
  refine Eq.trans (b := 1) ?_ (le_antisymm (Nat.pos_of_ne_zero hx) (hw x))
  unfold shift
  apply ite_eq_left
  exact True.intro

omit [LinearOrder A] in
lemma degree_split (w : E → ℕ) (hw : ∀ x, w x ≤ 1) (x : A → E) :
    degree (split w) x = ∑ i, w (x i) := sum_congr rfl fun _ _ => shift_split w hw _

theorem free_project [Fintype E] (e : A ≃ Fin d ⊕ Fin (r-d)) (j : Option B)
    (w : E → ℕ) (hw : ∀ i, w i ≤ 1) (ht : 0 < t + a)
    (hc : Fintype.card {x // w x = 0} = Fintype.card B + 1 - (t+a))
    (hd : Fintype.card {x // w x = 1} = t+a-1) (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d a h t =
      (finrank K (LinearMap.range (freeAction K e j (split w) h t).project) : ℤ) := by
  have he : {x // w x ≠ 0} ≃ {x // w x = 1} := Equiv.subtypeEquiv (Equiv.refl _) (fun x => by
    change w x ≠ 0 ↔ w x = 1
    have := hw x
    omega)
  rw [Signed.project_range]
  exact free_rank K e j (split w) ht hc ((Fintype.card_congr he).trans hd) h

abbrev Flag (A B : Type) [Fintype A] (h l : ℕ) :=
  Place A Unit (Option B) (Equiv.refl (Option B ⊕ Unit)) h (fun n => n = l)

def flagAction (e : A ≃ Fin d ⊕ Fin k) (B : Type) (h l : ℕ) :
    Signed K (Rows d k) (Flag A B h l) := action K e True

theorem flag_rank (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h l : ℕ) :
    finrank K (flagAction K e B h l).component =
      ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal k,
        if u.2 + v.2 = l then Rank.layerCell (Fintype.card B) 0 h 0 u v else 0 := by
  rw [flagAction, count]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [Rank.layerCell, Rank.wedgeMultiplicity, Rank.symMultiplicity, Fintype.card_unit,
    Fintype.card_option, Nat.multichoose_one, Nat.choose_zero_right, Nat.add_zero,
    Nat.sub_zero, ite_true, one_mul, mul_one]
  split_ifs <;> first | rfl | omega

theorem flag_top (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h l : ℕ)
    (hl : d + 1 < l) : (flagAction K e B h l).project = 0 := by
  rw [← LinearMap.range_eq_bot, Signed.project_range, ← Submodule.finrank_eq_zero (R := K),
    flag_rank]
  refine sum_eq_zero fun u hu => sum_eq_zero fun v _ => ?_
  split
  · rename_i he
    have hd := mem_antidiagonal.mp hu
    have hv : 1 < v.2 := by omega
    simp [Rank.layerCell, Rank.symMultiplicity, Nat.choose_eq_zero_of_lt hv]
  · rfl

theorem flag_euler (e : A ≃ Fin d ⊕ Fin (r-d)) (B : Type) [Fintype B] (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d 0 h 0 =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l * finrank K (flagAction K e B h l).component := by
  rw [Rank.layerTerm_cells]
  simp only [Nat.add_zero, ite_true, flag_rank, Nat.cast_sum, mul_sum]
  rw [sum_comm (s := range (d+2))]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm (s := range (d+2))]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v.2 ≤ 1
  · have hd := mem_antidiagonal.mp hu
    rw [sum_eq_single_of_mem (u.2 + v.2) (mem_range.mpr (by omega)), ite_eq_left rfl]
    intro l _ hl
    rw [ite_eq_right (Ne.symm hl), Nat.cast_zero, mul_zero]
  have he : Rank.layerCell (Fintype.card B) 0 h 0 u v = 0 := by
    simp [Rank.layerCell, Rank.symMultiplicity, Nat.choose_eq_zero_of_lt (lt_of_not_ge hv)]
  simp [he]

end GpFruit.Word.Slots
end
end

/- WordSlotsRelation -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace GpFruit.Word.Slots

section Transport

variable {K G X Y : Type} [Field K] [Group G] (D : Signed K G Y) (e : X ≃ Y)

def Signed.pull : Signed K G X where
  send g x := e.symm (D.send g (e x))
  weight g x := D.weight g (e x)
  send_one x := by rw [D.send_one, Equiv.symm_apply_apply]
  send_mul g f x := by rw [D.send_mul, Equiv.apply_symm_apply]
  weight_one x := D.weight_one (e x)
  weight_mul g f x := by rw [D.weight_mul, Equiv.apply_symm_apply]

def Signed.pullEquiv : D.component ≃ₗ[K] (D.pull e).component where
  toFun f := ⟨f.val ∘ e, by
    intro g x
    change f.val (e (e.symm (D.send g (e x)))) = D.weight g (e x) * f.val (e x)
    rw [Equiv.apply_symm_apply]
    exact f.property g (e x)⟩
  invFun f := ⟨f.val ∘ e.symm, by
    intro g y
    obtain ⟨x,rfl⟩ := e.surjective y
    change f.val (e.symm (D.send g (e x))) = D.weight g (e x) * f.val (e.symm (e x))
    rw [Equiv.symm_apply_apply]
    exact f.property g x⟩
  left_inv f := Subtype.ext (funext fun y => congrArg f.val (e.apply_symm_apply y))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val (e.symm_apply_apply x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Signed.pull_project [Fintype G] (f : X → K) (x : X) :
    (D.pull e).project f x = D.project (f ∘ e.symm) (e x) := by
  simp only [Signed.project_apply, Pi.smul_apply, Finset.sum_apply]
  refine congrArg (_ • ·) (sum_congr rfl fun g _ => ?_)
  change D.weight g (e (e.symm (D.send g⁻¹ (e x)))) * f (e.symm (D.send g⁻¹ (e x))) = _
  rw [Equiv.apply_symm_apply]
  rfl

end Transport

variable {A B : Type} [Fintype A] {h l d k r : ℕ}

structure Relation (A B : Type) (h l : ℕ) where
  s : Finset A
  letter : A → Option B
  v : Option B →₀ ℕ
  size : s.card = l
  forced : ∀ i ∈ s, letter i = none
  height : l + v.degree = h

omit [Fintype A] in
lemma Relation.ext {x y : Relation A B h l}
    (hs : x.s = y.s) (he : x.letter = y.letter) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  simp_all

def code (x : Relation A B h l) (i : A) : Option B ⊕ Unit :=
  if i ∈ x.s then .inr () else .inl (x.letter i)

omit [Fintype A] in
lemma code_high (x : Relation A B h l) (i : A) : high (code x i) ↔ i ∈ x.s := by
  by_cases h : i ∈ x.s <;> simp [code,h,high]

lemma code_degree (x : Relation A B h l) :
    degree (Equiv.refl _) (code x) = l := by
  unfold degree shift
  simp only [Equiv.refl_apply, code_high]
  rw [← sum_filter]
  simp [x.size]

def encode (x : Relation A B h l) : Flag A B h l :=
  ⟨(), code x, x.v, by rw [code_degree]; exact x.height, code_degree x⟩

lemma marks_encode (x : Relation A B h l) : marks True (encode x) = x.s := by
  ext i
  rw [marks_at, true_and]
  exact code_high x i

lemma flag_degree (x : Flag A B h l) : (marks True x).card = l := by
  have he : degree (Equiv.refl _) x.letter = l := x.level
  refine Eq.trans ?_ he
  simp only [degree, marks, true_and, shift, ← sum_filter, sum_const, smul_eq_mul, mul_one]

def plain : Option B ⊕ Unit → Option B
  | .inl b => b
  | .inr _ => none

def decode (x : Flag A B h l) : Relation A B h l where
  s := marks True x
  letter i := plain (x.letter i)
  v := x.v
  size := flag_degree x
  forced i hi := by
    have H : high (x.letter i) := ((marks_at _ _ _).mp hi).2
    cases he : x.letter i <;> simp [he, high, plain] at H ⊢
  height := (congrArg (· + x.v.degree) (show degree (Equiv.refl _) x.letter = l from
    x.level).symm).trans x.height

def relationEquiv (A B : Type) [Fintype A] (h l : ℕ) :
    Relation A B h l ≃ Flag A B h l where
  toFun := encode
  invFun := decode
  left_inv x := by
    refine Relation.ext (marks_encode x) ?_ rfl
    funext i
    change plain (code x i) = x.letter i
    by_cases hi : i ∈ x.s
    · rw [code, ite_eq_left hi, plain, x.forced i hi]
    · rw [code, ite_eq_right hi, plain]
  right_inv x := by
    refine Place.ext (Subsingleton.elim _ _) ?_ rfl
    funext i
    change code (decode x) i = x.letter i
    simp only [code, decode, marks_at, true_and, Equiv.refl_apply]
    cases he : x.letter i <;> simp [high, plain]

instance relationFintype [Fintype B] : Fintype (Relation A B h l) :=
  Fintype.ofEquiv _ (relationEquiv A B h l).symm

def relabel (π : Perm A) (x : Relation A B h l) : Relation A B h l where
  s := Digits.send π x.s
  letter := x.letter ∘ π.symm
  v := x.v
  size := (Digits.send_card π x.s).trans x.size
  forced i hi := by
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact x.forced j ((Digits.mem_send _ _ _).mp hi)
  height := x.height

lemma encode_relabel (π : Perm A) (x : Relation A B h l) :
    encode (relabel π x) = rename π (encode x) := by
  refine Place.ext rfl ?_ rfl
  funext i
  obtain ⟨j,rfl⟩ := π.surjective i
  rw [rename_at]
  change code (relabel π x) (π j) = code x j
  simp [code, relabel, Digits.mem_send]

variable [LinearOrder A] (K : Type) [Field K] (e : A ≃ Fin d ⊕ Fin k)

def relationAction (B : Type) (h l : ℕ) : Signed K (Rows d k) (Relation A B h l) :=
  (flagAction K e B h l).pull (relationEquiv A B h l)

lemma relation_single (x : Relation A B h l) (g : Rows d k) :
    (relationAction K e B h l).push g (Pi.single x 1) =
      (char K g * GpFruit.Silent.Tate.twist K (perm e g) x.s) •
        Pi.single (relabel (perm e g) x) 1 := by
  have hs : (relationAction K e B h l).send g x = relabel (perm e g) x := by
    apply (relationEquiv A B h l).injective
    exact ((relationEquiv A B h l).apply_symm_apply _).trans (encode_relabel _ x).symm
  have hw : (relationAction K e B h l).weight g x =
      char K g * GpFruit.Silent.Tate.twist K (perm e g) x.s := by
    rw [← marks_encode x]
    rfl
  rw [Signed.push_single, hs, hw]

variable [CharZero K]

theorem relation_rank (B : Type) [Fintype B] (h l : ℕ) :
    finrank K (relationAction K e B h l).component =
      ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal k,
        if u.2 + v.2 = l then Rank.layerCell (Fintype.card B) 0 h 0 u v else 0 := by
  rw [relationAction, ← ((flagAction K e B h l).pullEquiv (relationEquiv A B h l)).finrank_eq, flag_rank]

theorem relation_top (B : Type) [Fintype B] (h l : ℕ) (hl : d+1 < l) :
    (relationAction K e B h l).project = 0 := by
  apply LinearMap.ext
  intro f
  funext x
  rw [relationAction, Signed.pull_project, flag_top K e B h l hl]
  rfl

theorem relation_euler (e : A ≃ Fin d ⊕ Fin (r-d)) (B : Type) [Fintype B] (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d 0 h 0 =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l * finrank K (relationAction K e B h l).component := by
  rw [flag_euler K e B h]
  exact sum_congr rfl fun l _ => by rw [flag_rank, relation_rank]

end GpFruit.Word.Slots
end
end

/- WordSlots -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace GpFruit.Word.Slots

variable {K G X V : Type} [Field K] [Group G] [Fintype G] [Fintype X]
variable [AddCommGroup V] [Module K V]

def average (T : G → Module.End K V) : Module.End K V :=
  (Fintype.card G : K)⁻¹ • ∑ g, T g

def weighted (w : G → K) (T : G → Module.End K V) := average (fun g => w g • T g)

lemma basis_unit (b : Basis X K V) (x : X) : b.equivFun (b x) = Pi.single x 1 := by
  funext y
  rw [b.equivFun_self]
  by_cases h : x = y
  · subst y
    simp
  · simp [h, Ne.symm h]

lemma Signed.basis_average (D : Signed K G X) (b : Basis X K V) (T : G → Module.End K V)
    (hb : ∀ g x, T g (b x) = D.weight g x • b (D.send g x)) :
    b.equivFun.toLinearMap.comp (average T) = D.project.comp b.equivFun.toLinearMap := by
  apply b.ext
  intro x
  simp only [average, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearEquiv.coe_coe, map_smul, map_sum, hb, basis_unit, D.project_apply, D.push_single]

lemma Signed.basis_rank [CharZero K] (D : Signed K G X) (b : Basis X K V)
    (T : G → Module.End K V)
    (hb : ∀ g x, T g (b x) = D.weight g x • b (D.send g x)) :
    finrank K (LinearMap.range (average T)) = finrank K D.component := by
  rw [← b.equivFun.finrank_map_eq, ← LinearMap.range_comp, D.basis_average b T hb,
    LinearMap.range_comp_of_range_eq_top _ b.equivFun.range, D.project_range]

lemma Signed.basis_zero (D : Signed K G X) (b : Basis X K V) (T : G → Module.End K V)
    (hb : ∀ g x, T g (b x) = D.weight g x • b (D.send g x)) (h : D.project = 0) :
    average T = 0 := by
  have he := D.basis_average b T hb
  rw [h] at he
  apply LinearMap.ext
  intro x
  apply b.equivFun.injective
  rw [LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun he x

variable {d r a t h l : ℕ} {A B C D E : Type} [Fintype A] [LinearOrder A] [Fintype B]
variable (e : A ≃ Fin d ⊕ Fin (r-d))

section Free
variable [Fintype E] (j : Option B) (c : E ≃ C ⊕ D)

omit [Fintype E] in
lemma free_basis (b : Basis (Free A j c h t) K V) (T : Rows d (r-d) → Module.End K V)
    (hb : ∀ g x, T g (b x) = b (rename (perm e g) x)) (g : Rows d (r-d)) (x : Free A j c h t) :
    (char K g • T g) (b x) =
      (freeAction K e j c h t).weight g x • b ((freeAction K e j c h t).send g x) := by
  rw [LinearMap.smul_apply, hb]
  have hm : marks False x = ∅ := by ext i; simp [marks_at]
  change _ = (char K g * GpFruit.Silent.Tate.twist K (perm e g) (marks False x)) •
    b (rename (perm e g) x)
  simp [hm, GpFruit.Silent.Tate.twist]

theorem free_dimension [CharZero K] [Fintype C] [Fintype D] (ht : 0 < t + a)
    (hc : Fintype.card C = Fintype.card B + 1 - (t+a))
    (hd : Fintype.card D = t+a-1)
    (b : Basis (Free A j c h t) K V) (T : Rows d (r-d) → Module.End K V)
    (hb : ∀ g x, T g (b x) = b (rename (perm e g) x)) :
    Rank.layerTerm r (Fintype.card B) d a h t =
      (finrank K (LinearMap.range (weighted (char K) T)) : ℤ) := by
  rw [weighted, (freeAction K e j c h t).basis_rank b _ (free_basis e j c b T hb)]
  exact free_rank K e j c ht hc hd h

end Free

section Zero

omit [Fintype B] in
lemma relation_basis (b : Basis (Relation A B h l) K V)
    (T : Rows d (r-d) → Module.End K V)
    (hb : ∀ g x, T g (b x) =
      GpFruit.Silent.Tate.twist K (perm e g) x.s • b (relabel (perm e g) x))
    (g : Rows d (r-d)) (x : Relation A B h l) :
    (char K g • T g) (b x) =
      (relationAction K e B h l).weight g x • b ((relationAction K e B h l).send g x) := by
  have hs : (relationAction K e B h l).send g x = relabel (perm e g) x := by
    apply (relationEquiv A B h l).injective
    exact ((relationEquiv A B h l).apply_symm_apply _).trans (encode_relabel _ x).symm
  rw [hs, LinearMap.smul_apply, hb, smul_smul]
  change _ = (char K g * GpFruit.Silent.Tate.twist K (perm e g) (marks True (encode x))) • _
  rw [marks_encode]

variable [CharZero K]

theorem relation_projection (b : Basis (Relation A B h l) K V)
    (T : Rows d (r-d) → Module.End K V)
    (hb : ∀ g x, T g (b x) =
      GpFruit.Silent.Tate.twist K (perm e g) x.s • b (relabel (perm e g) x))
    (hl : d + 1 < l) : weighted (char K) T = 0 :=
  (relationAction K e B h l).basis_zero b _ (relation_basis e b T hb) (relation_top K e B h l hl)

variable {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

theorem relation_dimension (b : ∀ l, Basis (Relation A B h l) K (W l))
    (T : ∀ l, Rows d (r-d) → Module.End K (W l))
    (hb : ∀ l g x, T l g (b l x) =
      GpFruit.Silent.Tate.twist K (perm e g) x.s • b l (relabel (perm e g) x)) :
    Rank.layerTerm r (Fintype.card B) d 0 h 0 =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l *
        finrank K (LinearMap.range (weighted (char K) (T l))) := by
  rw [relation_euler K e B h]
  refine sum_congr rfl fun n _ => ?_
  rw [weighted, (relationAction K e B h n).basis_rank (b n) _
    (relation_basis e (b n) (T n) (hb n))]

end Zero
end GpFruit.Word.Slots
end
end

end
