import Mathlib

/-! Common definitions for the Paley pair calculation. -/

noncomputable section

namespace PaleyPair

open Polynomial Finset

variable {K : Type*} [Field K]

/-- A syzygy among the moving pair derivatives on a set of marks. -/
def Relation (S : Finset K) (p n s : ℕ) : Prop :=
  ∃ c : Fin n → Fin s → Fin s → K[X],
    c ≠ 0 ∧ (∀ r a b, (c r a b).natDegree < p) ∧
    ∀ z ∈ S, ∀ w ∈ S,
      ∑ r : Fin n, ∑ a : Fin s, ∑ b : Fin s,
        c r a b * C ((z ^ p) ^ (a : ℕ) * (w ^ p) ^ (b : ℕ)) *
          hasseDeriv (r : ℕ) ((X - C z) ^ n * (X - C w) ^ n) = 0

/-- Independent evaluations after shifting to one marked pole. -/
def PoleIndependent (S : Finset K) (p J s : ℕ) : Prop :=
  ∀ z ∈ S, ∀ f : Fin J → Fin s → K,
    (∀ w ∈ S, w ≠ z →
      ∑ j : Fin J, ∑ b : Fin s, f j b * ((z - w)⁻¹ ^ (j : ℕ) * (w ^ p) ^ (b : ℕ)) = 0) →
    f = 0

end PaleyPair

noncomputable section
/-! Hermite pairs, part 1. Compression in the second coordinate. -/

namespace PaleyMove

open Polynomial Finset

variable {K : Type*} [Field K]

/-- The univariate moving polynomial on two nodes. -/
def pair (m : ℕ) (u v : K) : K[X] := (X - C u)^m * (X - C v)^m

lemma pair_natDegree (m : ℕ) (u v : K) : (pair m u v).natDegree = 2*m := by
  unfold pair
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow, two_mul]

lemma pair_monic (m : ℕ) (u v : K) : (pair m u v).Monic :=
  ((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)

lemma pair_eval (m : ℕ) (u v t : K) :
    (pair m u v).eval t = (t-u)^m * (t-v)^m := by
  simp only [pair, eval_mul, eval_pow, eval_sub, eval_X, eval_C]

lemma pair_derivative (m : ℕ) (u v : K) :
    derivative (pair (m+1) u v) =
      C ((m+1 : ℕ) : K) * (C 2 * X - C (u+v)) * pair m u v := by
  unfold pair
  rw [derivative_mul, derivative_pow, derivative_pow]
  simp only [Nat.add_sub_cancel, map_sub, derivative_X, derivative_C, sub_zero, mul_one,
    pow_succ, map_add, map_ofNat]
  ring

lemma pair_low_recurrence (m : ℕ) (u v : K) :
    C (u*v) * derivative (pair m u v) =
      C (u+v) * (X * derivative (pair m u v)) - X * (X * derivative (pair m u v)) +
        C (m : K) * (C 2 * (X * pair m u v) - C (u+v) * pair m u v) := by
  cases m with
  | zero => simp [pair]
  | succ m =>
    rw [pair_derivative]
    simp only [pair, pow_succ, map_mul, map_add]
    ring

lemma pair_coeff_one (m : ℕ) (u v : K) :
    u * v * (pair m u v).coeff 1 =
      -(m : K) * (u+v) * (pair m u v).coeff 0 := by
  have h := congrArg (fun P : K[X] ↦ P.coeff 0) (pair_low_recurrence m u v)
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_mul_zero, coeff_derivative] at h
  push_cast at h
  linear_combination h

lemma pair_coeff_step (m r : ℕ) (u v : K) :
    ((r+2 : ℕ) : K) * u * v * (pair m u v).coeff (r+2) =
      ((r : K)+1-m) * (u+v) * (pair m u v).coeff (r+1) +
        (2*(m : K)-r) * (pair m u v).coeff r := by
  have h := congrArg (fun P : K[X] ↦ P.coeff (r+1)) (pair_low_recurrence m u v)
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_mul, coeff_derivative,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h ⊢
  have hr : (X * derivative (pair m u v)).coeff r = (pair m u v).coeff r * r := by
    cases r <;> simp [coeff_derivative]
  rw [hr] at h
  linear_combination h

variable {R : Type*}

/-- One of three extra factors from Hermite interpolation times an index monomial
    and a coefficient of the moving polynomial in the second coordinate. -/
def tile (Y Z : R → K) (L : Fin 3 → R → K) (d : ℕ) (j : Fin 3) (r a b : ℕ) : R → K :=
  fun i ↦ L j i * (Y i ^ a * Z i ^ b) * (pair d (Y i) (Z i)).coeff r

/-- Axis multipliers at all indices and the remaining multipliers at 0 and p. -/
abbrev TileIndex (d : ℕ) :=
  Fin 3 × ((Fin (2*d+1) × (Fin 25 ⊕ Fin 24)) ⊕ (Bool × Fin 24 × Fin 24))

def listed (Y Z : R → K) (L : Fin 3 → R → K) (p d : ℕ) : TileIndex d → (R → K)
  | (j, .inl (r, .inl a)) => tile Y Z L d j r a 0
  | (j, .inl (r, .inr b)) => tile Y Z L d j r 0 (b.val+1)
  | (j, .inr (e, a, b)) => tile Y Z L d j (if e then p else 0) (a.val+1) (b.val+1)

def tiles (Y Z : R → K) (L : Fin 3 → R → K) (p d : ℕ) : Submodule K (R → K) :=
  Submodule.span K (Set.range (listed Y Z L p d))

lemma tiles_bound (Y Z : R → K) (L : Fin 3 → R → K) (p d : ℕ) :
    Module.finrank K (tiles Y Z L p d) ≤ 294*(d+1)+3309 := by
  apply (finrank_range_le_card (R := K) (listed Y Z L p d)).trans
  simp only [TileIndex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

lemma tile_one (Y Z : R → K) (L : Fin 3 → R → K) (d : ℕ) (j : Fin 3) (a b : ℕ) :
    tile Y Z L d j 1 (a+1) (b+1) =
      (-(d : K)) • (tile Y Z L d j 0 (a+1) b + tile Y Z L d j 0 a (b+1)) := by
  funext i
  simp only [tile, Pi.smul_apply, smul_eq_mul, Pi.add_apply, pow_succ]
  linear_combination (L j i * (Y i ^ a * Z i ^ b)) * pair_coeff_one d (Y i) (Z i)

lemma tile_step (Y Z : R → K) (L : Fin 3 → R → K) (d : ℕ) (j : Fin 3) (r a b : ℕ) :
    ((r+2 : ℕ) : K) • tile Y Z L d j (r+2) (a+1) (b+1) =
      ((r : K)+1-d) • (tile Y Z L d j (r+1) (a+1) b + tile Y Z L d j (r+1) a (b+1)) +
      (2*(d : K)-r) • tile Y Z L d j r a b := by
  funext i
  simp only [tile, Pi.smul_apply, smul_eq_mul, Pi.add_apply, pow_succ]
  linear_combination (L j i * (Y i ^ a * Z i ^ b)) * pair_coeff_step d r (Y i) (Z i)

lemma tile_mem (Y Z : R → K) (L : Fin 3 → R → K) {p d : ℕ} [CharP K p]
    (hp : 2 ≤ p) (hd : 2*d = p+1) (j : Fin 3) (r a b : ℕ)
    (hr : r ≤ 2*d) (ha : a < 25) (hb : b < 25) :
    tile Y Z L d j r a b ∈ tiles Y Z L p d := by
  let W := tiles Y Z L p d
  have base : ∀ i, listed Y Z L p d i ∈ W :=
    fun i ↦ Submodule.subset_span (Set.mem_range_self i)
  induction r using Nat.strong_induction_on generalizing a b with
  | ind r ih =>
    cases b with
    | zero => exact base (j, .inl (⟨r, by omega⟩, .inl ⟨a, ha⟩))
    | succ b =>
      cases a with
      | zero => exact base (j, .inl (⟨r, by omega⟩, .inr ⟨b, by omega⟩))
      | succ a =>
        cases r with
        | zero => exact base (j, .inr (false, ⟨a, by omega⟩, ⟨b, by omega⟩))
        | succ r =>
          cases r with
          | zero =>
            rw [tile_one]
            exact W.smul_mem _ (W.add_mem (ih 0 (by omega) _ _ (by omega) ha (by omega))
              (ih 0 (by omega) _ _ (by omega) (by omega) hb))
          | succ r =>
            by_cases he : r+2 = p
            · rw [show r+1+1 = p from he]
              exact base (j, .inr (true, ⟨a, by omega⟩, ⟨b, by omega⟩))
            have hne : ((r+2 : ℕ) : K) ≠ 0 := by
              rw [Ne, CharP.cast_eq_zero_iff K p]
              rintro ⟨k, hk⟩
              have hk2 : 2 ≤ k := by
                by_contra! h
                interval_cases k <;> simp at hk
                omega
              have hl : p*2 ≤ p*k := Nat.mul_le_mul_left p hk2
              omega
            apply (W.smul_mem_iff hne).mp
            rw [tile_step]
            exact W.add_mem (W.smul_mem _
              (W.add_mem (ih (r+1) (by omega) _ _ (by omega) ha (by omega))
                (ih (r+1) (by omega) _ _ (by omega) (by omega) hb)))
              (W.smul_mem _ (ih r (by omega) _ _ (by omega) (by omega) (by omega)))

lemma tile_eval_mem (Y Z : R → K) (L : Fin 3 → R → K) {p d : ℕ} [CharP K p]
    (hp : 2 ≤ p) (hd : 2*d = p+1) (j : Fin 3) (a b : Fin 25) (t : K) :
    (fun i ↦ L j i * (Y i ^ a.val * Z i ^ b.val) * ((t-Y i)^d * (t-Z i)^d)) ∈
      tiles Y Z L p d := by
  have he : (fun i ↦ L j i * (Y i ^ a.val * Z i ^ b.val) * ((t-Y i)^d * (t-Z i)^d)) =
      ∑ r ∈ range (2*d+1), t^r • tile Y Z L d j r a b := by
    funext i
    rw [← pair_eval, eval_eq_sum_range, pair_natDegree, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [tile, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _
    (tile_mem Y Z L hp hd j r a b (by simpa using hr) a.isLt b.isLt)

end PaleyMove

/-! Hermite interpolation of coefficient vectors modulo a subspace. -/

namespace PaleyMove

open Polynomial Finset

variable {K : Type*} [Field K] {R : Type*}

/-- The scalar kernel of the Hermite data including one top coefficient. -/
lemma hermite_zero {S : Finset K} {n : ℕ} (hc : S.card = n)
    {P : K[X]} (hP : P.natDegree ≤ 2*n) (ht : P.coeff (2*n) = 0)
    (hv : ∀ t ∈ S, P.eval t = 0) (hd : ∀ t ∈ S, (derivative P).eval t = 0) :
    P = 0 := by
  classical
  by_contra h0
  have hs : S ⊆ P.roots.toFinset := fun t h ↦
    Multiset.mem_toFinset.mpr ((mem_roots h0).mpr (hv t h))
  have hdeg : 2*n ≤ P.natDegree := calc
    2*n = ∑ _ ∈ S, 2 := by simp [hc, mul_comm]
    _ ≤ ∑ t ∈ S, P.roots.count t := by
      apply Finset.sum_le_sum
      intro t h
      rw [count_roots]
      exact (one_lt_rootMultiplicity_iff_isRoot h0).mpr ⟨hv t h, hd t h⟩
    _ ≤ ∑ t ∈ P.roots.toFinset, P.roots.count t := Finset.sum_le_sum_of_subset hs
    _ = P.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ P.natDegree := card_roots' _
  rw [← le_antisymm hP hdeg, coeff_natDegree, leadingCoeff_eq_zero] at ht
  contradiction

lemma hermite_mem [Fintype R] {S : Finset K} {n : ℕ} (hc : S.card = n)
    (F : R → K[X]) (V : Submodule K (R → K)) (hF : ∀ i, (F i).natDegree ≤ 2*n)
    (ht : (fun i ↦ (F i).coeff (2*n)) ∈ V)
    (hv : ∀ t ∈ S, (fun i ↦ (F i).eval t) ∈ V)
    (hd : ∀ t ∈ S, (fun i ↦ (derivative (F i)).eval t) ∈ V)
    (k : ℕ) : (fun i ↦ (F i).coeff k) ∈ V := by
  classical
  by_contra h
  obtain ⟨f, hf, hV⟩ := Submodule.exists_le_ker_of_notMem h
  let c : R → K := fun i ↦ f (Pi.single i 1)
  have rep : ∀ u : R → K, f u = ∑ i, c i * u i := by
    intro u
    have eu : u = ∑ i, u i • (Pi.single i (1 : K) : R → K) := by
      funext j
      simp [Pi.single_apply]
    conv_lhs => rw [eu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let P : K[X] := ∑ i, C (c i) * F i
  have co : ∀ j, P.coeff j = f (fun i ↦ (F i).coeff j) := by
    intro j
    simp only [P, finsetSum_coeff, coeff_C_mul, rep]
  have hp : P = 0 := by
    apply hermite_zero hc
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (natDegree_C_mul_le _ _).trans (hF i)
    · rw [co]
      exact hV ht
    · intro t h
      have hz : f (fun i ↦ (F i).eval t) = 0 := hV (hv t h)
      simpa only [rep, P, eval_finsetSum, eval_mul, eval_C] using hz
    · intro t h
      have hz : f (fun i ↦ (derivative (F i)).eval t) = 0 := hV (hd t h)
      simpa only [rep, P, map_sum, derivative_mul, derivative_C, zero_mul, zero_add,
        eval_finsetSum, eval_mul, eval_C] using hz
  exact hf (by rw [← co, hp, coeff_zero])

end PaleyMove

/-! A polynomial relation when all coefficient vectors lie in a small subspace. -/

namespace PaleyMove

open Polynomial Finset

variable {K : Type*} [Field K] {R J : Type*} [Fintype J] {p t : ℕ}

lemma poly_short {p : ℕ} (hp : 0 < p) (P : degreeLT K p) : P.val.natDegree < p := by
  by_cases h : P.val = 0
  · simpa [h] using hp
  exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp P.property)

def combination (F : J → R → K[X]) (c : J → degreeLT K p) (i : R) : K[X] :=
  ∑ j, (c j).val * F j i

lemma combination_mem (F : J → R → K[X]) (V : Submodule K (R → K))
    (hm : ∀ j k, (fun i ↦ (F j i).coeff k) ∈ V) (c : J → degreeLT K p) (k : ℕ) :
    (fun i ↦ (combination F c i).coeff k) ∈ V := by
  have e : (fun i ↦ (combination F c i).coeff k) =
      ∑ j, ∑ ab ∈ antidiagonal k, (c j).val.coeff ab.1 • (fun i ↦ (F j i).coeff ab.2) := by
    funext i
    simp only [combination, finsetSum_coeff, coeff_mul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [e]
  exact V.sum_mem fun j _ ↦ V.sum_mem fun ab _ ↦ V.smul_mem _ (hm j ab.2)

def columnMap (p t : ℕ) (F : J → R → K[X]) (V : Submodule K (R → K))
    (hm : ∀ j k, (fun i ↦ (F j i).coeff k) ∈ V) :
    (J → degreeLT K p) →ₗ[K] (Fin (p+t) → V) where
  toFun c k := ⟨_, combination_mem F V hm c k⟩
  map_add' c e := by
    funext k
    apply Subtype.ext
    funext i
    change (combination F (c+e) i).coeff k =
      (combination F c i).coeff k + (combination F e i).coeff k
    simp only [combination, Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib,
      coeff_add]
  map_smul' a c := by
    funext k
    apply Subtype.ext
    funext i
    change (combination F (a • c) i).coeff k = a • (combination F c i).coeff k
    simp only [combination, Pi.smul_apply, Submodule.coe_smul_of_tower,
      smul_mul_assoc, ← Finset.smul_sum]
    rw [← C_mul', coeff_C_mul, smul_eq_mul]

lemma short_relation [Fintype R] (hp : 0 < p)
    (F : J → R → K[X]) (V : Submodule K (R → K))
    (hm : ∀ j k, (fun i ↦ (F j i).coeff k) ∈ V)
    (hd : ∀ j i, (F j i).natDegree ≤ t)
    (hc : (p+t) * Module.finrank K V < Fintype.card J * p) :
    ∃ c : J → K[X], c ≠ 0 ∧ (∀ j, (c j).natDegree < p) ∧
      ∀ i, ∑ j, c j * F j i = 0 := by
  let : Module.Finite K (degreeLT K p) := Module.Finite.equiv (degreeLTEquiv K p).symm
  have hdim : Module.finrank K (degreeLT K p) = p := by
    rw [(degreeLTEquiv K p).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hlt : Module.finrank K (Fin (p+t) → V) < Module.finrank K (J → degreeLT K p) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simpa only [hdim, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, Nat.cast_id] using hc
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := columnMap p t F V hm) hlt
  obtain ⟨c, h0, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨fun j ↦ (c j).val, ?_, fun j ↦ poly_short hp _, ?_⟩
  · intro he
    exact hne (funext fun j ↦ Subtype.ext (congrFun he j))
  intro i
  change combination F c i = 0
  have hb : (combination F c i).natDegree ≤ p+t-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact natDegree_mul_le.trans (by
      have := poly_short hp (c j)
      have := hd j i
      omega)
  rw [LinearMap.mem_ker] at h0
  ext k
  rw [coeff_zero]
  by_cases hk : k < p+t
  · have hx := congrArg Subtype.val (congrFun h0 ⟨k,hk⟩)
    exact congrFun hx i
  exact coeff_eq_zero_of_natDegree_lt (by omega)

end PaleyMove

/-! Hermite transfer and the moving-pair relation. -/

namespace PaleyMove

open Polynomial Finset

variable {K : Type*} [Field K] {R : Type*} {p n d : ℕ} {S : Finset K}

def factors (x z : R → K) (j : Fin 3) (i : R) : K :=
  if j = 0 then 1 else if j = 1 then x i + z i else x i * z i

lemma pair_top (d : ℕ) (u v : K) : (pair d u v).coeff (2*d) = 1 := by
  rw [← pair_natDegree d u v]
  exact (pair_monic _ _ _).coeff_natDegree

lemma transfer [Fintype R] [CharP K p] (hp : 2 ≤ p) (hd : 2*d = p+1)
    (hn : n=d+1) (hc : S.card=n)
    (x z Y Z : R → K)
    (hx : ∀ i, ∀ t ∈ S, (t - x i)^d = (t^p - Y i)^d)
    (hz : ∀ i, ∀ t ∈ S, (t - z i)^d = (t^p - Z i)^d)
    (a b : Fin 25) (k : ℕ) :
    (fun i ↦ (C (Y i ^ a.val * Z i ^ b.val) * pair n (x i) (z i)).coeff k) ∈
      tiles Y Z (factors x z) p d := by
  let W := tiles Y Z (factors x z) p d
  let F := fun i ↦ C (Y i ^ a.val * Z i ^ b.val) * pair n (x i) (z i)
  let B := fun (t : K) (j : Fin 3) (i : R) ↦
    factors x z j i * (Y i ^ a.val * Z i ^ b.val) * ((t-x i)^d * (t-z i)^d)
  have hB : ∀ t ∈ S, ∀ j, B t j ∈ W := by
    intro t ht j
    have he : B t j = (fun i ↦ factors x z j i * (Y i ^ a.val * Z i ^ b.val) *
        ((t^p-Y i)^d * (t^p-Z i)^d)) := by
      funext i
      simp only [B, hx i t ht, hz i t ht]
    rw [he]
    exact tile_eval_mem Y Z (factors x z) hp hd j a b _
  apply hermite_mem hc F W
  · intro i
    exact (natDegree_C_mul_le _ _).trans (pair_natDegree _ _ _).le
  · have h := tile_mem Y Z (factors x z) hp hd 0 (2*d) a b le_rfl a.isLt b.isLt
    unfold tile at h
    have hf : ∀ i, factors x z 0 i = 1 := by intro i; rfl
    simpa only [F, W, hf, coeff_C_mul, pair_top, one_mul, mul_one] using h
  · intro t ht
    have hv : (fun i ↦ (F i).eval t) = t^2 • B t 0 - t • B t 1 + B t 2 := by
      funext i
      simp only [F, B, eval_mul, eval_C, pair_eval, hn, pow_succ,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, factors]
      norm_num
      ring
    rw [hv]
    exact W.add_mem (W.sub_mem (W.smul_mem _ (hB t ht 0))
      (W.smul_mem _ (hB t ht 1))) (hB t ht 2)
  · intro t ht
    have hv : (fun i ↦ (derivative (F i)).eval t) =
        (n : K) • ((2*t) • B t 0 - B t 1) := by
      funext i
      simp only [F, B, derivative_mul, derivative_C, zero_mul, zero_add, hn, pair_derivative,
        eval_mul, eval_C, eval_X, eval_sub, pair_eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        factors]
      norm_num
      ring
    rw [hv]
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ (hB t ht 0)) (hB t ht 1))

lemma size_margin (hP : 100000 ≤ p) (hd : 2*d = p+1) (hn : n=d+1) :
    (p+2*n)*(294*(d+1)+3309) < Fintype.card (Fin n × Fin 25 × Fin 25) * p := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h : 50000 ≤ d := by omega
  rw [hn]
  nlinarith [Nat.mul_le_mul_left d h]

/-- A polynomial relation among the moving pair columns with both multiplier
    exponents below 25 and all coefficient degrees strictly below p. -/
theorem moving_relation [CharP K p] (hp : p.Prime) (hP : 100000 ≤ p)
    (hd : 2*d = p+1) (hn : n=d+1) (hc : S.card=n)
    (he : ∀ z ∈ S, ∀ t ∈ S, (t-z)^d = (t^p-z^p)^d) :
    PaleyPair.Relation S p n 25 := by
  let x : S × S → K := fun i ↦ i.1.val
  let z : S × S → K := fun i ↦ i.2.val
  let Y : S × S → K := fun i ↦ (x i)^p
  let Z : S × S → K := fun i ↦ (z i)^p
  let W := tiles Y Z (factors x z) p d
  let A : Fin n × Fin 25 × Fin 25 → S × S → K[X] :=
    fun j i ↦ C (Y i ^ j.2.1.val * Z i ^ j.2.2.val) *
      hasseDeriv j.1.val (pair n (x i) (z i))
  have hm : ∀ j k, (fun i ↦ (A j i).coeff k) ∈ W := by
    intro j k
    have h := transfer hp.two_le hd hn hc x z Y Z
      (fun i ↦ he i.1.val i.1.property) (fun i ↦ he i.2.val i.2.property)
      j.2.1 j.2.2 (k+j.1.val)
    have e : (fun i ↦ (A j i).coeff k) =
        ((Nat.choose (k+j.1.val) j.1.val : ℕ) : K) •
        (fun i ↦ (C (Y i ^ j.2.1.val * Z i ^ j.2.2.val) *
          pair n (x i) (z i)).coeff (k+j.1.val)) := by
      funext i
      simp only [A, coeff_C_mul, hasseDeriv_coeff, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact W.smul_mem _ h
  have hb : ∀ j i, (A j i).natDegree ≤ 2*n := by
    intro j i
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_hasseDeriv_le _ _).trans
    rw [pair_natDegree]
    exact Nat.sub_le _ _
  have hdim : (p+2*n)*Module.finrank K W <
      Fintype.card (Fin n × Fin 25 × Fin 25) * p :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (tiles_bound Y Z (factors x z) p d))
      (size_margin hP hd hn)
  obtain ⟨c, hne, hdeg, hzero⟩ := short_relation hp.pos A W hm hb hdim
  refine ⟨fun r a b ↦ c (r,a,b), ?_, fun r a b ↦ hdeg (r,a,b), ?_⟩
  · intro h
    apply hne
    funext j
    exact congrFun (congrFun (congrFun h j.1) j.2.1) j.2.2
  intro u hu v hv
  have h := hzero (⟨u,hu⟩, ⟨v,hv⟩)
  simpa only [A, x, z, Y, Z, pair, Fintype.sum_prod_type, mul_assoc] using h

end PaleyMove
end

/-! Binomial elimination in the pole argument for the Paley clique gap. -/

noncomputable section

namespace PaleyPole

open Polynomial Finset

variable {K : Type*} [Field K]

/-- Binomial coefficients with negative lower argument read as zero. -/
def band (K : Type*) [Field K] (u j r : ℕ) : K :=
  if j ≤ r then (u.choose (r-j) : K) else 0

lemma cast_choose_ne_zero {p u k : ℕ} [CharP K p]
    (hp : p.Prime) (hu : u < p) (hk : k ≤ u) : (u.choose k : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  exact hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt hu hk)

/-- Combining neighboring rows raises the binomial's upper index by one
and inserts a factor vanishing in the chosen column. -/
lemma band_step (u j r l : ℕ) :
    ((u:K)+1) * band K u (j+1) r +
      ((j:K)-l) * (band K u j r + band K u (j+1) r) =
      band K (u+1) j r * ((r:K)-l) := by
  rcases lt_trichotomy j r with hj | hj | hj
  · let k := r - (j+1)
    have hr : r = j + (k+1) := by dsimp [k]; omega
    have hcalc : ((u:K)+1) * (u.choose k : K) =
        ((u+1).choose (k+1) : K) * ((k:K)+1) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq u k)
    rw [band, band, band, ite_eq_left (by omega : j+1 ≤ r),
      ite_eq_left (by omega : j ≤ r), ite_eq_left (by omega : j ≤ r),
      show r-(j+1) = k from rfl, show r-j=k+1 by omega, hcalc,
      Nat.choose_succ_succ', Nat.cast_add, hr, Nat.cast_add, Nat.cast_add,
      Nat.cast_one]
    ring
  · subst r
    simp [band]
  · simp [band, show ¬ j ≤ r by omega, show ¬ j+1 ≤ r by omega]

lemma remove_scalar {D A : K[X]} {c : K} (hc : c ≠ 0) (h : D ∣ C c * A) : D ∣ A := by
  have h' := dvd_mul_of_dvd_right h (C c⁻¹)
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] using h'

/-- Successively remove the smallest possibly active index. Only the largest
index remains after the last elimination. -/
lemma band_extract {p n : ℕ} [CharP K p] (hp : p.Prime) (m : Fin n)
    (D : K[X]) (k u : ℕ) (A : Fin n → K[X]) (hku : k ≤ m.val) (hm : m.val ≤ u)
    (hu : u+k < p)
    (haway : ∀ r : Fin n, r.val+k < m.val ∨ m.val < r.val → D ∣ A r)
    (hrow : ∀ j ≤ k, D ∣ ∑ r : Fin n, C (band K u j r.val) * A r) :
    D ∣ A m := by
  induction k generalizing u A with
  | zero =>
    have h := hrow 0 le_rfl
    rw [← add_sum_erase _ _ (mem_univ m)] at h
    have hrest : D ∣ ∑ r ∈ univ.erase m, C (band K u 0 r.val) * A r := by
      apply dvd_sum
      intro r hr
      have hne : r.val ≠ m.val := fun e => (mem_erase.mp hr).1 (Fin.ext e)
      exact dvd_mul_of_dvd_right (haway r (by omega)) _
    have htop := dvd_sub h hrest
    rw [add_sub_cancel_right, band, ite_eq_left (Nat.zero_le _), Nat.sub_zero] at htop
    exact remove_scalar (cast_choose_ne_zero hp (by omega) hm) htop
  | succ k ih =>
    let l := m.val-(k+1)
    let A' : Fin n → K[X] := fun r => C ((r.val:K)-l) * A r
    have haw : ∀ r : Fin n, r.val+k < m.val ∨ m.val < r.val → D ∣ A' r := by
      intro r hr
      by_cases he : r.val = l
      · simp [A', he]
      · exact dvd_mul_of_dvd_right (haway r (by dsimp [l] at he; omega)) _
    have hrow' : ∀ j ≤ k, D ∣ ∑ r : Fin n, C (band K (u+1) j r.val) * A' r := by
      intro j hj
      have h1 := hrow j (by omega)
      have h2 := hrow (j+1) (by omega)
      have h3 := dvd_add (dvd_mul_of_dvd_right h2 (C ((u:K)+1)))
        (dvd_mul_of_dvd_right (dvd_add h1 h2) (C ((j:K)-l)))
      convert h3 using 1
      simp only [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro r _
      dsimp [A']
      rw [← mul_assoc, ← map_mul, ← band_step]
      simp only [map_add, map_mul]
      ring
    have htop := ih (u+1) A' (by omega) (by omega) (by omega) haw hrow'
    have hml : (m.val:K) - l ≠ 0 := by
      rw [← Nat.cast_sub (by dsimp [l]; omega), Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by dsimp [l]; omega) (by omega)
    exact remove_scalar hml htop

end PaleyPole



/-! A Frobenius substitution and its degree obstruction. -/

noncomputable section

namespace PaleyPole

open Polynomial Finset

variable {K : Type*} [Field K]

/-- Reading off a coefficient in one Frobenius block recovers the
corresponding coefficient of the original polynomial. -/
lemma block_coeff {p s : ℕ} (A : Fin s → K[X]) (hA : ∀ i, (A i).natDegree < p)
    (i : Fin s) {k : ℕ} (hk : k < p) :
    (∑ j : Fin s, A j * X ^ (p * j.val)).coeff (k + p * i.val) = (A i).coeff k := by
  rw [finsetSum_coeff, sum_eq_single i]
  · exact coeff_mul_X_pow ..
  · intro j _ hji
    rw [coeff_mul_X_pow']
    rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => hji (Fin.ext e)) with hlt | hgt
    · have hmul : p * (j.val+1) ≤ p * i.val := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      rw [ite_eq_left (by omega)]
      exact coeff_eq_zero_of_natDegree_lt ((hA j).trans_le (by omega))
    · have hmul : p * (i.val+1) ≤ p * j.val := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      rw [ite_eq_right (by omega)]
  · simp

lemma frobenius_dvd {p N s : ℕ} [CharP K p] (hp : p.Prime) (hNp : N ≤ p)
    (z : K) (A : Fin s → K[X])
    (h : (X - C z) ^ N ∣ ∑ i : Fin s, A i * C ((z ^ p) ^ i.val)) :
    (X - C z) ^ N ∣ ∑ i : Fin s, A i * X ^ (p * i.val) := by
  let : Fact p.Prime := ⟨hp⟩
  have hbase : (X - C z) ^ N ∣ X ^ p - C (z ^ p) := by
    rw [map_pow, ← sub_pow_char]
    exact pow_dvd_pow _ hNp
  have hdiff : (X - C z) ^ N ∣
      (∑ i : Fin s, A i * X ^ (p * i.val)) -
      (∑ i : Fin s, A i * C ((z ^ p) ^ i.val)) := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← mul_sub, pow_mul, map_pow]
    exact dvd_mul_of_dvd_right (dvd_trans hbase (sub_dvd_pow_sub_pow _ _ _)) _
  simpa only [sub_add_cancel] using dvd_add hdiff h

lemma multiplicity_count {N : ℕ} {f : K[X]} {S : Finset K}
    (hf : f ≠ 0) (h : ∀ z ∈ S, (X-C z)^N ∣ f) : S.card * N ≤ f.natDegree := by
  have hprod : (∏ z ∈ S, (X-C z)^N) ∣ f := by
    apply Finset.prod_dvd_of_coprime _ h
    intro a _ b _ hab
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  have hd := natDegree_le_of_dvd hprod hf
  rw [natDegree_prod S (fun z => (X-C z)^N) (fun z _ => pow_ne_zero _ (X_sub_C_ne_zero z))] at hd
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] using hd

/-- The degree of a nonzero leading block cannot support the required
orders of vanishing at all marks. -/
lemma degree_obstruction {p N s : ℕ} [CharP K p] (hp : p.Prime) (hNp : N ≤ p)
    {S : Finset K} (hsize : p * s ≤ S.card * N)
    (A : Fin s → K[X]) (hA : ∀ i, (A i).natDegree < p)
    (i : Fin s) (hi : A i ≠ 0)
    (h : ∀ z ∈ S, (X-C z)^N ∣ ∑ j : Fin s, A j * C ((z^p)^j.val)) : False := by
  let f := ∑ j : Fin s, A j * X ^ (p * j.val)
  have hf : f ≠ 0 := by
    intro e
    have hcoeff := block_coeff A hA i (hA i)
    change f.coeff _ = _ at hcoeff
    rw [e, coeff_zero, coeff_natDegree] at hcoeff
    exact hi (leadingCoeff_eq_zero.mp hcoeff.symm)
  have hdeg : f.natDegree ≤ p*s-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have hj := Nat.mul_le_mul_left p (show j.val+1 ≤ s from j.isLt)
    rw [Nat.mul_add, Nat.mul_one] at hj
    have := hA j
    omega
  have hroots : S.card * N ≤ f.natDegree :=
    multiplicity_count hf (fun z hz => frobenius_dvd hp hNp z A (h z hz))
  have hpos : 0 < p*s := Nat.mul_pos hp.pos (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  omega

end PaleyPole



/-! Convert the polynomial Hasse syzygy into a sum indexed by the exponent
of the second factor. -/

noncomputable section

namespace PaleyPole

open Polynomial Finset

variable {K : Type*} [Field K]

lemma hasse_shift_power (z : K) (n k : ℕ) :
    hasseDeriv k ((X-C z)^n) =
      (X-C z)^(n-k) * C (n.choose k : K) := by
  let f := (X-C z)^n
  have h : (taylor (X : K[X]) (f.map C)).coeff k = hasseDeriv k f := by
    rw [taylor_coeff, hasseDeriv_map, eval_map]
    exact comp_X
  have e : taylor (X : K[X]) (f.map C) = (X+C (X-C z))^n := by
    dsimp [f]
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, taylor_pow, map_sub,
      taylor_X, taylor_C, map_sub, add_sub_assoc]
  rw [e, coeff_X_add_C_pow, ← C_eq_natCast] at h
  exact h.symm

lemma pair_hasse (z w : K) {n : ℕ} (r : Fin n) :
    hasseDeriv r.val ((X-C z)^n * (X-C w)^n) =
      ∑ j ∈ range n, C (band K n j r.val) * C (n.choose j : K) *
        (X-C z)^j * (X-C w)^(n-j) * (X-C z)^(n-r.val) := by
  rw [mul_comm, hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => hasseDeriv i ((X-C w)^n) * hasseDeriv j ((X-C z)^n))]
  rw [← sum_subset (range_mono (show r.val.succ ≤ n from r.isLt))
    (f := fun j => C (band K n j r.val) * C (n.choose j : K) *
      (X-C z)^j * (X-C w)^(n-j) * (X-C z)^(n-r.val)) (by
        intro j _ hj
        have he : ¬j ≤ r.val := by simpa [Nat.lt_succ_iff] using hj
        simp [band, he])]
  apply sum_congr rfl
  intro j hj
  have hjr : j ≤ r.val := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [hasse_shift_power, hasse_shift_power, band, ite_eq_left hjr,
    show n-(r.val-j) = j+(n-r.val) by omega, pow_add]
  ring

/-- The terms indexed by the first power label after specializing at a mark. -/
def atMark {n s : ℕ} (p : ℕ) (c : Fin n → Fin s → Fin s → K[X]) (z : K)
    (r : Fin n) (b : Fin s) : K[X] :=
  ∑ a : Fin s, c r a b * C ((z^p)^a.val)

def jetTerm {n s : ℕ} (p : ℕ) (c : Fin n → Fin s → Fin s → K[X])
    (z : K) (m r : Fin n) (b : Fin s) : K[X] :=
  (X-C z)^(m.val-r.val) * atMark p c z r b

def jetSum {n s : ℕ} (p : ℕ) (c : Fin n → Fin s → Fin s → K[X])
    (z : K) (m : Fin n) (j : ℕ) (b : Fin s) : K[X] :=
  ∑ r : Fin n, C (band K n j r.val) * jetTerm p c z m r b

lemma sum_swap_ends {α β γ M : Type*} [AddCommMonoid M]
    (A : Finset α) (B : Finset β) (D : Finset γ)
    (f : α → β → γ → M) (g : γ → β → α → M)
    (he : ∀ a b d, f a b d = g d b a) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, f a b d) =
      ∑ d ∈ D, ∑ b ∈ B, ∑ a ∈ A, g d b a := by
  trans ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b d
  · exact sum_congr rfl (fun _ _ => sum_comm)
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  simp only [he]

lemma pole_identity {n s : ℕ} (p : ℕ) (c : Fin n → Fin s → Fin s → K[X])
    (z w : K) (m : Fin n) (htop : ∀ r : Fin n, m < r → ∀ a b, c r a b = 0)
    (h : ∑ r : Fin n, ∑ a : Fin s, ∑ b : Fin s,
        c r a b * C ((z ^ p) ^ a.val * (w ^ p) ^ b.val) *
          hasseDeriv r.val ((X - C z) ^ n * (X - C w) ^ n) = 0) :
    ∑ j ∈ range n, ∑ b : Fin s,
       ((X-C z)^j * jetSum p c z m j b) *
         ((X-C w)^(n-j) * C ((n.choose j : K) * (w^p)^b.val)) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero (n-m.val) (X_sub_C_ne_zero z))
  rw [mul_zero]
  refine Eq.trans ?_ h
  symm
  let f := fun (r : Fin n) (b : Fin s) (j : ℕ) =>
    atMark p c z r b * C ((w^p)^b.val) *
      (C (band K n j r.val) * C (n.choose j : K) *
        (X-C z)^j * (X-C w)^(n-j) * (X-C z)^(n-r.val))
  trans ∑ r : Fin n, ∑ b : Fin s, ∑ j ∈ range n, f r b j
  · apply sum_congr rfl
    intro r _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    dsimp only [f]
    rw [← mul_sum, ← pair_hasse, atMark, sum_mul, sum_mul]
    apply sum_congr rfl
    intro a _
    simp only [map_mul, mul_assoc]
  simp only [jetSum, mul_sum, sum_mul]
  apply sum_swap_ends
  intro r b j
  dsimp only [f, jetTerm]
  by_cases hr : m < r
  · simp [atMark, htop r hr]
  · rw [show n-r.val = n-m.val+(m.val-r.val) by omega, pow_add, map_mul]
    ring

end PaleyPole



/-! Recover divisibility in each column of the moving system, one power
of the local parameter at a time. -/

noncomputable section

namespace PaleyPole

open Polynomial Finset

variable {K : Type*} [Field K]

lemma scalar_columns {S : Finset K} {p n J s : ℕ} [CharP K p]
    (hp : p.Prime) (hn : n < p) (hJ : J ≤ n)
    (hi : PaleyPair.PoleIndependent S p J s) {z : K} (hz : z ∈ S)
    (B : ℕ → Fin s → K) (hbig : ∀ j, J ≤ j → ∀ b, B j b = 0)
    (h : ∀ w ∈ S, ∑ j ∈ range n, ∑ b : Fin s,
       B j b * ((z-w)^(n-j) * ((n.choose j : K) * (w^p)^b.val)) = 0) :
    ∀ j b, B j b = 0 := by
  let f := fun (j : Fin J) (b : Fin s) => B j.val b * (n.choose j.val : K)
  have hf : f = 0 := by
    apply hi z hz
    intro w hw hwz
    have hw' : z-w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwz)
    apply mul_left_cancel₀ (pow_ne_zero n hw')
    rw [mul_zero]
    refine Eq.trans ?_ (h w hw)
    let g := fun j : ℕ => ∑ b : Fin s,
      B j b * (n.choose j : K) * ((z-w)⁻¹^j * (w^p)^b.val)
    change (z-w)^n * (∑ j : Fin J, g j.val) = _
    rw [Fin.sum_univ_eq_sum_range g, mul_sum]
    rw [← sum_subset (range_mono hJ)
      (f := fun j => ∑ b : Fin s, B j b * ((z-w)^(n-j) *
        ((n.choose j : K) * (w^p)^b.val))) (by
          intro j _ hj
          have hjJ : J ≤ j := Nat.le_of_not_lt (fun hlt => hj (mem_range.mpr hlt))
          simp [hbig j hjJ])]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := (mem_range.mp hj).le.trans hJ
    dsimp only [g]
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [pow_sub₀ _ hw' hjn, inv_pow]
    ring
  intro j b
  by_cases hj : j < J
  · have eq : B j b * (n.choose j : K) = 0 := congrFun (congrFun hf ⟨j,hj⟩) b
    exact (mul_eq_zero.mp eq).resolve_right (cast_choose_ne_zero hp hn (hj.le.trans hJ))
  · exact hbig j (by omega) b

lemma lift_columns {S : Finset K} {p n J s : ℕ} [CharP K p]
    (hp : p.Prime) (hn : n < p) (hJ : J ≤ n)
    (hi : PaleyPair.PoleIndependent S p J s) {z : K} (hz : z ∈ S)
    (A : ℕ → Fin s → K[X]) (hpow : ∀ j b, (X-C z)^j ∣ A j b)
    (h : ∀ w ∈ S, ∑ j ∈ range n, ∑ b : Fin s,
       A j b * ((X-C w)^(n-j) * C ((n.choose j : K) * (w^p)^b.val)) = 0) :
    ∀ t ≤ J, ∀ j b, (X-C z)^t ∣ A j b := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    have hd : ∀ j b, ∃ B, A j b = (X-C z)^t * B := ih (by omega)
    choose B hB using hd
    have hne := pow_ne_zero t (X_sub_C_ne_zero z)
    have hbig : ∀ j, J ≤ j → ∀ b, (B j b).eval z = 0 := by
      intro j hj b
      have hhigh : (X-C z)^(t+1) ∣ A j b :=
        dvd_trans (pow_dvd_pow _ (by omega : t+1 ≤ j)) (hpow j b)
      rw [pow_succ, hB, mul_dvd_mul_iff_left hne] at hhigh
      exact dvd_iff_isRoot.mp hhigh
    have hval : ∀ w ∈ S, ∑ j ∈ range n, ∑ b : Fin s,
        (B j b).eval z * ((z-w)^(n-j) * ((n.choose j : K) * (w^p)^b.val)) = 0 := by
      intro w hw
      have hpoly : ∑ j ∈ range n, ∑ b : Fin s,
          B j b * ((X-C w)^(n-j) * C ((n.choose j : K) * (w^p)^b.val)) = 0 := by
        apply mul_left_cancel₀ hne
        rw [mul_zero]
        refine Eq.trans ?_ (h w hw)
        simp only [mul_sum, hB, mul_assoc]
      simpa only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_zero]
        using congrArg (eval z) hpoly
    have hout := scalar_columns hp hn hJ hi hz (fun j b => (B j b).eval z) hbig hval
    intro j b
    rw [pow_succ, hB, mul_dvd_mul_iff_left hne]
    exact dvd_iff_isRoot.mpr (hout j b)

end PaleyPole



/-! Contradiction between a moving Hermite syzygy and independence at a pole.
Local dependencies, in order, are PairDefs, PoleBand, PoleDegree,
PoleIdentity, and PoleLift. -/

noncomputable section

namespace PaleyPole

open Polynomial Finset

variable {K : Type*} [Field K]

lemma highest_row {n s : ℕ} (c : Fin n → Fin s → Fin s → K[X]) (hc : c ≠ 0) :
    ∃ (m : Fin n) (a b : Fin s), c m a b ≠ 0 ∧
      ∀ r : Fin n, m < r → ∀ i j, c r i j = 0 := by
  classical
  let T : Finset (Fin n) := univ.filter (fun r => ∃ i j, c r i j ≠ 0)
  have ht : T.Nonempty := by
    by_contra h
    apply hc
    funext r i j
    by_contra hn
    exact h ⟨r, mem_filter.mpr ⟨mem_univ _, i, j, hn⟩⟩
  let m := T.max' ht
  obtain ⟨a,b,hne⟩ := (mem_filter.mp (show m ∈ T from max'_mem _ _)).2
  refine ⟨m,a,b,hne,?_⟩
  intro r hr i j
  by_contra hn
  have hrt : r ∈ T := mem_filter.mpr ⟨mem_univ _,i,j,hn⟩
  exact (not_le.mpr hr) (le_max' _ _ hrt)

lemma extract_at_mark {S : Finset K} {p n J N s : ℕ} [CharP K p]
    (hp : p.Prime) (hpn : n+N < p) (hJ : J ≤ n) (hNJ : 2*N ≤ J)
    (hi : PaleyPair.PoleIndependent S p J s)
    (c : Fin n → Fin s → Fin s → K[X]) (m : Fin n)
    (htop : ∀ r : Fin n, m < r → ∀ a b, c r a b = 0)
    {z : K} (hz : z ∈ S)
    (h : ∀ w ∈ S, ∑ r : Fin n, ∑ a : Fin s, ∑ b : Fin s,
        c r a b * C ((z ^ p) ^ a.val * (w ^ p) ^ b.val) *
          hasseDeriv r.val ((X - C z) ^ n * (X - C w) ^ n) = 0)
    (b : Fin s) : (X-C z)^N ∣ atMark p c z m b := by
  have hd := lift_columns hp (show n < p by omega) hJ hi hz
    (fun j b => (X-C z)^j * jetSum p c z m j b)
    (fun _ _ => dvd_mul_right _ _)
    (fun w hw => pole_identity p c z w m htop (h w hw)) J le_rfl
  let k := min m.val (N-1)
  have haway : ∀ r : Fin n, r.val+k < m.val ∨ m.val < r.val →
      (X-C z)^N ∣ jetTerm p c z m r b := by
    intro r hr
    rcases hr with hr | hr
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show N ≤ m.val-r.val by
        dsimp only [k] at hr
        omega)) _
    · have e := htop r hr
      simp [jetTerm, atMark, e]
  have hrows : ∀ j ≤ k,
      (X-C z)^N ∣ ∑ r : Fin n, C (band K n j r.val) * jetTerm p c z m r b := by
    intro j hj
    have hle : j + N ≤ J := by dsimp only [k] at hj; omega
    have he := dvd_trans (pow_dvd_pow (X-C z) hle) (hd j b)
    rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero z))] at he
    exact he
  have hfinal := band_extract hp m ((X-C z)^N) k n
    (fun r => jetTerm p c z m r b) (min_le_left _ _) m.isLt.le
    (by dsimp only [k]; omega) haway hrows
  simpa only [jetTerm, Nat.sub_self, pow_zero, one_mul] using hfinal

/-- The general pole criterion. -/
theorem no_relation {S : Finset K} {p n J N s : ℕ} [CharP K p]
    (hp : p.Prime) (hpn : n+N < p) (hJ : J ≤ n) (hNJ : 2*N ≤ J)
    (hsize : p*s ≤ S.card*N)
    (hr : PaleyPair.Relation S p n s) (hi : PaleyPair.PoleIndependent S p J s) :
    False := by
  obtain ⟨c,hc,hdeg,h⟩ := hr
  obtain ⟨m,a,b,hne,htop⟩ := highest_row c hc
  refine degree_obstruction hp (show N ≤ p by omega) hsize
    (fun i => c m i b) (fun i => hdeg m i b) a hne ?_
  intro z hz
  exact extract_at_mark hp hpn hJ hNJ hi c m htop hz (h z hz) b

/-- Numerical specialization for the remaining large prime case. -/
theorem prime_contradiction {S : Finset K} {p n d : ℕ} [CharP K p]
    (hp : p.Prime) (hP : 100000 ≤ p) (hd : 2*d=p+1) (hn : n=d+1) (hc : S.card=n)
    (hr : PaleyPair.Relation S p n 25) (hi : PaleyPair.PoleIndependent S p 100 25) :
    False := by
  exact no_relation (N := 50) hp (by omega) (by omega) (by omega) (by omega) hr hi

end PaleyPole
end
end
end
end
end
