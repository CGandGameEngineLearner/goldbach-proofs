import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockSlices

noncomputable section
namespace FCCC.CB4

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS
open scoped Classical Topology

-- ============================================================================
-- Section 1: Elementary exponential and Poisson tail bounds
-- ============================================================================

lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (show 0 < 3 by norm_num)
  have hs : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs] at hb
  have h1 := (abs_le.mp hb).2
  have h2 : |x| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) ≤ x ^ 2 / 2 := by
    have hax : |x| ^ 3 ≤ |x| ^ 2 := by
      have h0 : 0 ≤ |x| ^ 2 := sq_nonneg |x|
      nlinarith
    rw [sq_abs] at hax
    norm_num [Nat.factorial]
    nlinarith [sq_nonneg x]
  linarith

lemma tsum_pow_ge_two_le {μ : ℝ} (hμ : 0 ≤ μ) :
    Summable (fun m : ℕ => μ ^ (m + 2) / ((m + 2).factorial : ℝ)) ∧
    (∑' m : ℕ, μ ^ (m + 2) / ((m + 2).factorial : ℝ)) ≤ μ ^ 2 * Real.exp μ := by
  have hg : Summable (fun m : ℕ => μ ^ 2 * (μ ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial μ).mul_left (μ ^ 2)
  have hle (m : ℕ) : μ ^ (m + 2) / ((m + 2).factorial : ℝ) ≤ μ ^ 2 * (μ ^ m / (m.factorial : ℝ)) := by
    rw [pow_add, mul_div_assoc', mul_comm (μ ^ m) (μ ^ 2)]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast Nat.factorial_le (by omega : m ≤ m + 2)
  have hs := Summable.of_nonneg_of_le (fun m => by positivity) hle hg
  refine ⟨hs, (hs.tsum_le_tsum hle hg).trans_eq ?_⟩
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ]; congr 1
  exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) μ).symm

-- ============================================================================
-- Section 2: Shifted neighborhoods and periodic coloring with zero wrap collision
-- ============================================================================

def shiftE {l : ℕ} (x : X' l) (e : EI') : E' l :=
  (fun i => x i + (e.1 i : ZMod (l + 3)), e.2)

def edgeVertsZ (e : EI') : Finset Z :=
  {e.1, fun i => e.1 i + if i = e.2 then 1 else 0}

def nbhdVerts (S : Finset EI') : Finset Z :=
  S.biUnion edgeVertsZ

def nbhd (S : Finset EI') : Finset EI' :=
  (nbhdVerts S).biUnion fun z =>
    Finset.univ.biUnion fun d : Fin 3 =>
      {(z, d), (fun i => z i - if i = d then 1 else 0, d)}

lemma subset_nbhd (S : Finset EI') : S ⊆ nbhd S := by
  intro ⟨z, d⟩ he
  have hz : z ∈ nbhdVerts S :=
    Finset.mem_biUnion.mpr ⟨(z, d), he, by simp [edgeVertsZ]⟩
  refine Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, ?_⟩⟩
  simp

def radOf (S : Finset EI') : ℕ :=
  (nbhd S).sup (fun e => Finset.univ.sup fun i : Fin 3 => (e.1 i).natAbs) + 2

lemma radOf_pos (S : Finset EI') : 2 ≤ radOf S := by
  dsimp [radOf]; omega

lemma coord_abs_lt_rad (S : Finset EI') {e : EI'} (he : e ∈ nbhd S) (i : Fin 3) :
    (e.1 i).natAbs < radOf S - 1 := by
  have h1 : (e.1 i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => (e.1 j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => (e.1 j).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun j : Fin 3 => (e.1 j).natAbs) ≤
      (nbhd S).sup (fun e => Finset.univ.sup fun j : Fin 3 => (e.1 j).natAbs) :=
    Finset.le_sup (f := fun e => Finset.univ.sup fun j : Fin 3 => (e.1 j).natAbs) he
  dsimp [radOf]; omega

lemma zmod_intCast_inj_of_abs_lt {m : ℕ} {a b : ℤ} {R : ℕ}
    (hR : 2 * R < m) (ha : a.natAbs < R) (hb : b.natAbs < R)
    (he : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hd : (m : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp he.symm
  have hbd : (a - b).natAbs < m := by omega
  have h0 : a - b = 0 := by
    by_contra hne
    have hle : m ≤ (a - b).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
      (Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hd))
    omega
  omega

lemma shiftE_injOn_nbhd (S : Finset EI') {l : ℕ} (hl : 2 * radOf S < l + 3) (x : X' l) :
    Set.InjOn (shiftE x) (nbhd S : Set EI') := by
  intro e1 he1 e2 he2 heq
  have h1 : (fun i => x i + (e1.1 i : ZMod (l + 3))) = fun i => x i + (e2.1 i : ZMod (l + 3)) :=
    congrArg Prod.fst heq
  have h2 : e1.2 = e2.2 := congrArg (Prod.snd : E' l → Fin 3) heq
  have hfst : e1.1 = e2.1 := funext fun i => by
    have hi : (e1.1 i : ZMod (l + 3)) = (e2.1 i : ZMod (l + 3)) := add_left_cancel (congrFun h1 i)
    exact zmod_intCast_inj_of_abs_lt hl
      (lt_trans (coord_abs_lt_rad S he1 i) (by have := radOf_pos S; omega))
      (lt_trans (coord_abs_lt_rad S he2 i) (by have := radOf_pos S; omega)) hi
  exact Prod.ext hfst h2

lemma shiftE_tip_eq {l : ℕ} (x : X' l) (e : EI') :
    tip' (shiftE x e) = fun i => x i + ((e.1 i + if i = e.2 then 1 else 0 : ℤ) : ZMod (l + 3)) := by
  funext i; dsimp [tip', shiftE]
  split_ifs <;> push_cast <;> ring

lemma swap_comm_outside_nbhd (S : Finset EI') {l : ℕ} (x : X' l)
    {e : EI'} (he : e ∈ S) {e' : E' l} (he' : e' ∉ (nbhd S).image (shiftE x)) :
    Equiv.swap (shiftE x e).1 (tip' (shiftE x e)) * Equiv.swap e'.1 (tip' e') =
    Equiv.swap e'.1 (tip' e') * Equiv.swap (shiftE x e).1 (tip' (shiftE x e)) := by
  have hmem_v (v : Z) (hv : v ∈ edgeVertsZ e) (d : Fin 3) :
      ((fun i => x i + (v i : ZMod (l + 3))), d) ∈ (nbhd S).image (shiftE x) := by
    refine Finset.mem_image.mpr ⟨(v, d), ?_, rfl⟩
    have hv' : v ∈ nbhdVerts S := Finset.mem_biUnion.mpr ⟨e, he, hv⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv', Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, by simp⟩⟩
  have hmem_m (v : Z) (hv : v ∈ edgeVertsZ e) (d : Fin 3) :
      ((fun i => x i + ((v i - if i = d then 1 else 0 : ℤ) : ZMod (l + 3))), d) ∈
        (nbhd S).image (shiftE x) := by
    refine Finset.mem_image.mpr ⟨((fun i => v i - if i = d then 1 else 0), d), ?_, rfl⟩
    have hv' : v ∈ nbhdVerts S := Finset.mem_biUnion.mpr ⟨e, he, hv⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv', Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, by simp⟩⟩
  have hdisj (v : Z) (hv : v ∈ edgeVertsZ e) :
      (fun i => x i + (v i : ZMod (l + 3))) ≠ e'.1 ∧
      (fun i => x i + (v i : ZMod (l + 3))) ≠ tip' e' := by
    constructor
    · intro h; apply he'
      have := hmem_v v hv e'.2
      rwa [show ((fun i => x i + (v i : ZMod (l + 3))), e'.2) = e' from Prod.ext h rfl] at this
    · intro h; apply he'
      have heq : (fun i => x i + ((v i - if i = e'.2 then 1 else 0 : ℤ) : ZMod (l + 3))) = e'.1 := by
        funext i; have hi := congrFun h i; dsimp [tip'] at hi
        split_ifs at hi ⊢ <;> push_cast <;> linear_combination hi
      have := hmem_m v hv e'.2
      rwa [show ((fun i => x i + ((v i - if i = e'.2 then 1 else 0 : ℤ) : ZMod (l + 3))), e'.2) = e'
        from Prod.ext heq rfl] at this
  have h1 : (shiftE x e).1 ≠ e'.1 ∧ (shiftE x e).1 ≠ tip' e' :=
    hdisj e.1 (by simp [edgeVertsZ])
  have h2 : tip' (shiftE x e) ≠ e'.1 ∧ tip' (shiftE x e) ≠ tip' e' := by
    have := hdisj (fun i => e.1 i + if i = e.2 then 1 else 0) (by simp [edgeVertsZ])
    rwa [← shiftE_tip_eq x e] at this
  apply Equiv.ext; intro y
  simp only [Equiv.Perm.mul_apply]
  by_cases ha : y = (shiftE x e).1
  · subst ha
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.1 h2.2,
      Equiv.swap_apply_of_ne_of_ne h1.1 h1.2, Equiv.swap_apply_left]
  by_cases hb : y = tip' (shiftE x e)
  · subst hb
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.1 h1.2,
      Equiv.swap_apply_of_ne_of_ne h2.1 h2.2, Equiv.swap_apply_right]
  by_cases hc : y = e'.1
  · subst hc
    rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h1.2.symm h2.2.symm]
  · by_cases hd : y = tip' e'
    · subst hd
      rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h1.1.symm h2.1.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hc hd, Equiv.swap_apply_of_ne_of_ne ha hb,
        Equiv.swap_apply_of_ne_of_ne hc hd]

def colorMod (L₀ l : ℕ) (hL : 0 < L₀) (x : X' l) : Fin 3 → Fin (2 * L₀) :=
  fun i =>
    let q := (l + 3) / L₀
    let v := (x i).val
    if v < q * L₀ then ⟨Nat.mod v L₀, lt_of_lt_of_le (Nat.mod_lt v hL) (by omega)⟩
    else ⟨L₀ + (v - q * L₀), by
      have : v < l + 3 := (x i).val_lt
      have : l + 3 < q * L₀ + L₀ := by
        have h1 := Nat.div_add_mod (l + 3) L₀
        have h2 : Nat.mod (l + 3) L₀ < L₀ := Nat.mod_lt (l + 3) hL
        have h3 : q * L₀ = L₀ * q := mul_comm _ _
        change L₀ * q + Nat.mod (l + 3) L₀ = l + 3 at h1
        omega
      omega⟩

lemma colorMod_disjoint_nbhd (S : Finset EI') {l : ℕ}
    (L₀ : ℕ) (hL : L₀ = 2 * radOf S + 2) (hl : L₀ ≤ l + 3)
    {x y : X' l} (hne : x ≠ y)
    (hcol : colorMod L₀ l (by omega) x = colorMod L₀ l (by omega) y) :
    Disjoint ((nbhd S).image (shiftE x)) ((nbhd S).image (shiftE y)) := by
  rw [Finset.disjoint_left]
  intro e' h1 h2
  obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨e2, he2, heq⟩ := Finset.mem_image.mp h2
  have hxy : ∃ i : Fin 3, x i ≠ y i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hxy
  have hci := congrFun hcol i
  have hci_val := congrArg Fin.val hci
  dsimp [colorMod] at hci_val
  set q := (l + 3) / L₀
  set a := (x i).val
  set b := (y i).val
  have ha_lt : a < l + 3 := (x i).val_lt
  have hb_lt : b < l + 3 := (y i).val_lt
  have hab_ne : a ≠ b := fun h => hi (ZMod.val_injective (l + 3) h)
  have hpos_L : 0 < L₀ := by omega
  have hdiff_ge : L₀ ≤ (x i - y i).val ∧ L₀ ≤ (y i - x i).val := by
    split_ifs at hci_val with hax hby hby
    · have hmod : Nat.mod a L₀ = Nat.mod b L₀ := hci_val
      have hdvd : L₀ ∣ (if a ≤ b then b - a else a - b) := by
        split_ifs with hab
        · have h1 : L₀ * (a / L₀) + Nat.mod a L₀ = a := Nat.div_add_mod a L₀; have h2 : L₀ * (b / L₀) + Nat.mod b L₀ = b := Nat.div_add_mod b L₀
          have hle_d : a / L₀ ≤ b / L₀ := Nat.div_le_div_right hab
          refine ⟨b / L₀ - a / L₀, ?_⟩
          have hmul : L₀ * (b / L₀ - a / L₀) = L₀ * (b / L₀) - L₀ * (a / L₀) :=
            Nat.mul_sub_left_distrib L₀ (b / L₀) (a / L₀)
          have hle_m : L₀ * (a / L₀) ≤ L₀ * (b / L₀) := Nat.mul_le_mul_left L₀ hle_d
          omega
        · have h1 : L₀ * (a / L₀) + Nat.mod a L₀ = a := Nat.div_add_mod a L₀; have h2 : L₀ * (b / L₀) + Nat.mod b L₀ = b := Nat.div_add_mod b L₀
          have hle_d : b / L₀ ≤ a / L₀ := Nat.div_le_div_right (le_of_not_ge hab)
          refine ⟨a / L₀ - b / L₀, ?_⟩
          have hmul : L₀ * (a / L₀ - b / L₀) = L₀ * (a / L₀) - L₀ * (b / L₀) :=
            Nat.mul_sub_left_distrib L₀ (a / L₀) (b / L₀)
          have hle_m : L₀ * (b / L₀) ≤ L₀ * (a / L₀) := Nat.mul_le_mul_left L₀ hle_d
          omega
      have hqL : q * L₀ ≤ l + 3 := Nat.div_mul_le_self (l + 3) L₀
      have hge1 : L₀ ≤ if a ≤ b then b - a else a - b :=
        Nat.le_of_dvd (by split_ifs with hab <;> omega) hdvd
      have hle1 : (if a ≤ b then b - a else a - b) ≤ (q - 1) * L₀ := by
        obtain ⟨k, hk⟩ := hdvd
        have hlt_q : (if a ≤ b then b - a else a - b) < q * L₀ := by
          have hax' : a < q * L₀ := hax
          have hby' : b < q * L₀ := hby
          by_cases hab : a ≤ b <;> simp only [hab, ↓reduceIte] <;> omega
        rw [hk] at hlt_q ⊢
        have hklt : k < q := by nlinarith
        calc L₀ * k = k * L₀ := mul_comm _ _
          _ ≤ (q - 1) * L₀ := Nat.mul_le_mul_right L₀ (by omega)
      have hge2 : L₀ ≤ l + 3 - (if a ≤ b then b - a else a - b) := by
        have h1' : (q - 1) * L₀ + L₀ = q * L₀ := by
          have hq1 : 1 ≤ q := Nat.div_pos hl hpos_L
          zify [hq1]; ring
        omega
      have hval_sub (u v : ZMod (l + 3)) (huv : u.val ≤ v.val) :
          (v - u).val = v.val - u.val ∧ (u - v).val = if u.val = v.val then 0 else l + 3 - (v.val - u.val) := by
        have hv : v.val < l + 3 := v.val_lt
        have hu : u.val < l + 3 := u.val_lt
        have hvu : v - u = ((v.val - u.val : ℕ) : ZMod (l + 3)) := by
          rw [Nat.cast_sub huv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        constructor
        · rw [hvu, ZMod.val_natCast_of_lt (by omega)]
        · split_ifs with he
          · rw [ZMod.val_injective _ he, sub_self, ZMod.val_zero]
          · have h1 : u - v = ((l + 3 - (v.val - u.val) : ℕ) : ZMod (l + 3)) := by
              have hcast : ((l + 3 - (v.val - u.val) : ℕ) : ZMod (l + 3)) + (v - u) = 0 := by
                rw [hvu, ← Nat.cast_add, show l + 3 - (v.val - u.val) + (v.val - u.val) = l + 3 by omega]
                exact ZMod.natCast_self (l + 3)
              have := eq_neg_of_add_eq_zero_left hcast
              rw [show u - v = -(v - u) by ring]; exact this.symm
            rw [h1, ZMod.val_natCast_of_lt (by omega)]
      by_cases hab : a ≤ b
      · rw [if_pos hab] at hge1 hge2
        have hv := hval_sub (x i) (y i) hab
        rw [if_neg hab_ne] at hv
        exact ⟨by rw [hv.2]; exact hge2, by rw [hv.1]; exact hge1⟩
      · rw [if_neg hab] at hge1 hge2
        have hv := hval_sub (y i) (x i) (le_of_not_ge hab)
        rw [if_neg hab_ne.symm] at hv
        exact ⟨by rw [hv.1]; exact hge1, by rw [hv.2]; exact hge2⟩
    · have : Nat.mod a L₀ < L₀ := Nat.mod_lt a hpos_L
      change Nat.mod a L₀ = L₀ + (b - q * L₀) at hci_val; omega
    · have : Nat.mod b L₀ < L₀ := Nat.mod_lt b hpos_L
      change L₀ + (a - q * L₀) = Nat.mod b L₀ at hci_val; omega
    · change L₀ + (a - q * L₀) = L₀ + (b - q * L₀) at hci_val
      have : q * L₀ ≤ a := not_lt.mp hax
      have : q * L₀ ≤ b := not_lt.mp hby
      exact (hab_ne (by omega)).elim
  have heq_i := congrFun (congrArg Prod.fst heq) i
  dsimp [shiftE] at heq_i
  have hsub : x i - y i = ((e2.1 i - e1.1 i : ℤ) : ZMod (l + 3)) := by
    push_cast; linear_combination -heq_i
  have hsub2 : y i - x i = ((e1.1 i - e2.1 i : ℤ) : ZMod (l + 3)) := by
    push_cast; linear_combination heq_i
  have hbd1 : (e1.1 i).natAbs < radOf S - 1 := coord_abs_lt_rad S he1 i
  have hbd2 : (e2.1 i).natAbs < radOf S - 1 := coord_abs_lt_rad S he2 i
  have hd_lt : (e2.1 i - e1.1 i).natAbs < L₀ := by omega
  by_cases hnn : 0 ≤ e2.1 i - e1.1 i
  · have : (x i - y i).val = (e2.1 i - e1.1 i).toNat := by
      rw [hsub, ← Int.toNat_of_nonneg hnn]; simp only [Int.cast_natCast]
      exact ZMod.val_natCast_of_lt (by omega)
    omega
  · have hnn2 : 0 ≤ e1.1 i - e2.1 i := by omega
    have : (y i - x i).val = (e1.1 i - e2.1 i).toNat := by
      rw [hsub2, ← Int.toNat_of_nonneg hnn2]; simp only [Int.cast_natCast]
      exact ZMod.val_natCast_of_lt (by omega)
    omega

-- ============================================================================
-- Section 3: Poisson edge/time-window splitting and bad-event exponential tail
-- ============================================================================

def mergeW {l : ℕ} (w1 w2 : W' l) : W' l := fun e => w1 e ∪ w2 e

def restrictW {l : ℕ} (A : Finset (E' l)) (w : W' l) : W' l :=
  fun e => if e ∈ A then w e else ∅

def sliceRaw {l : ℕ} (D : ℕ) (w : W' l) (j : Fin D) : W' l :=
  fun e => (w e).filter fun t => (j.val : ℝ) / (D : ℝ) ≤ t ∧ t < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ)

def BadD (S : Finset EI') {l D : ℕ} (x : X' l) (w : W' l) : Prop :=
  ∃ j : Fin D, 2 ≤ tickCount ((nbhd S).image (shiftE x)) (sliceRaw D w j)

lemma clock'_append {l n1 n2 : ℕ} (e1 : Fin n1 → E' l) (e2 : Fin n2 → E' l)
    (t1 : Fin n1 → ℝ) (t2 : Fin n2 → ℝ) :
    clock' (Fin.append e1 e2) (Fin.append t1 t2) = mergeW (clock' e1 t1) (clock' e2 t2) := by
  funext a; ext u
  simp only [clock', mergeW, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hei, rfl⟩
    induction i using Fin.addCases with
    | left i1 => left; exact ⟨i1, by simpa only [Fin.append_left] using hei, by simp⟩
    | right i2 => right; exact ⟨i2, by simpa only [Fin.append_right] using hei, by simp⟩
  · rintro (⟨i1, hei, rfl⟩ | ⟨i2, hei, rfl⟩)
    · exact ⟨Fin.castAdd n2 i1, by simpa using hei, by simp⟩
    · exact ⟨Fin.natAdd n1 i2, by simpa using hei, by simp⟩

lemma mergeW_empty_left {l : ℕ} (w : W' l) : mergeW (fun _ => ∅) w = w := by
  funext e; simp [mergeW]

lemma mergeW_empty_right {l : ℕ} (w : W' l) : mergeW w (fun _ => ∅) = w := by
  funext e; simp [mergeW]

lemma mergeW_assoc {l : ℕ} (w1 w2 w3 : W' l) :
    mergeW (mergeW w1 w2) w3 = mergeW w1 (mergeW w2 w3) := by
  funext e; simp [mergeW, Finset.union_assoc]

lemma clock'_eq_empty_zero {l : ℕ} (e : Fin 0 → E' l) (t : Fin 0 → ℝ) :
    clock' e t = fun _ => ∅ := by
  funext a; ext u; simp [clock']

lemma restrictW_mergeW_disjoint {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {w1 w2 : W' l} (h1 : ∀ e, e ∉ A → w1 e = ∅) (h2 : ∀ e, e ∉ B → w2 e = ∅) :
    restrictW A (mergeW w1 w2) = w1 := by
  funext e; dsimp [restrictW, mergeW]
  by_cases he : e ∈ A
  · rw [ite_eq_left he, h2 e (Finset.disjoint_left.mp hAB he), Finset.union_empty]
  · rw [ite_eq_right he, h1 e he]

lemma restrictW_mergeW_left {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {w1 w2 : W' l} (h1 : ∀ e, e ∉ A → w1 e = ∅) (h2 : ∀ e, e ∉ B → w2 e = ∅) :
    restrictW B (mergeW w1 w2) = w2 := by
  funext e; dsimp [restrictW, mergeW]
  by_cases he : e ∈ B
  · rw [ite_eq_left he, h1 e (Finset.disjoint_right.mp hAB he), Finset.empty_union]
  · rw [ite_eq_right he, h2 e he]

lemma clock'_support {l n : ℕ} {A : Finset (E' l)} {e : Fin n → E' l} (he : ∀ i, e i ∈ A)
    (t : Fin n → ℝ) (a : E' l) (ha : a ∉ A) : clock' e t a = ∅ := by
  ext u; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i hei; exact fun _ => ha (hei ▸ he i)

lemma tickCount_mergeW_disjoint {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {w1 w2 : W' l} (h1 : ∀ e, e ∉ A → w1 e = ∅) (h2 : ∀ e, e ∉ B → w2 e = ∅) :
    tickCount (A ∪ B) (mergeW w1 w2) = tickCount A w1 + tickCount B w2 := by
  dsimp [tickCount]
  rw [Finset.sum_union hAB]
  congr 1
  · refine Finset.sum_congr rfl fun e he => by
      simp [mergeW, h2 e (Finset.disjoint_left.mp hAB he)]
  · refine Finset.sum_congr rfl fun e he => by
      simp [mergeW, h1 e (Finset.disjoint_right.mp hAB he)]

lemma tickCount_mergeW_le {l : ℕ} (A : Finset (E' l)) (w1 w2 : W' l) :
    tickCount A (mergeW w1 w2) ≤ tickCount A w1 + tickCount A w2 := by
  dsimp [tickCount]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => Finset.card_union_le (w1 e) (w2 e)

lemma tickCount_union_of_supp {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {w : W' l} (h : ∀ e, e ∉ A → w e = ∅) :
    tickCount (A ∪ B) w = tickCount A w := by
  dsimp [tickCount]; rw [Finset.sum_union hAB]
  have hz : ∑ e ∈ B, (w e).card = 0 := Finset.sum_eq_zero fun e he => by
    rw [h e (Finset.disjoint_right.mp hAB he), Finset.card_empty]
  omega

def poisEW {l : ℕ} (A : Finset (E' l)) (lo hi a : ℝ) (G : W' l → ℝ) : ℝ :=
  ∑' n : ℕ, (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
    if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0

def PoisBd {l : ℕ} (G : W' l → ℝ) : Prop :=
  (∃ B₀ C : ℝ, 0 ≤ B₀ ∧ 1 ≤ C ∧ ∀ w, |G w| ≤ B₀ * C ^ tickCount Finset.univ w) ∧
  (∀ n (e : Fin n → E' l), Measurable (fun t : Fin n → ℝ => G (clock' e t)))

lemma poisBd_of_bdd {l : ℕ} {G : W' l → ℝ} (B₀ : ℝ) (hB₀ : 0 ≤ B₀)
    (hbd : ∀ w, |G w| ≤ B₀) (hmeas : ∀ n (e : Fin n → E' l), Measurable (fun t => G (clock' e t))) :
    PoisBd G :=
  ⟨⟨B₀, 1, hB₀, le_rfl, fun w => by simpa using hbd w⟩, hmeas⟩

lemma poisBd_mul {l : ℕ} {G1 G2 : W' l → ℝ} (h1 : PoisBd G1) (h2 : PoisBd G2) :
    PoisBd (fun w => G1 w * G2 w) := by
  obtain ⟨⟨B1, C1, hB1, hC1, hbd1⟩, hm1⟩ := h1
  obtain ⟨⟨B2, C2, hB2, hC2, hbd2⟩, hm2⟩ := h2
  refine ⟨⟨B1 * B2, C1 * C2, by positivity, by nlinarith, fun w => ?_⟩,
    fun n e => (hm1 n e).mul (hm2 n e)⟩
  rw [abs_mul, mul_pow]
  calc |G1 w| * |G2 w|
      ≤ (B1 * C1 ^ tickCount Finset.univ w) * (B2 * C2 ^ tickCount Finset.univ w) :=
        mul_le_mul (hbd1 w) (hbd2 w) (abs_nonneg _) (by positivity)
    _ = B1 * B2 * (C1 ^ tickCount Finset.univ w * C2 ^ tickCount Finset.univ w) := by ring

lemma poisBd_pow_tick {l : ℕ} (A : Finset (E' l)) {C : ℝ} (hC : 1 ≤ C) :
    PoisBd (fun w : W' l => C ^ tickCount A w) := by
  refine ⟨⟨1, C, by norm_num, hC, fun w => ?_⟩, fun n e => ?_⟩
  · rw [one_mul, abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ hC (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  · have hnull : (volume : Measure (Fin n → ℝ)) {t | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 := by
      have h : {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} =
          ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {t : Fin n → ℝ | t i = t j} := by ext t; simp
      rw [h]; exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
        measure_iUnion_null fun hij => volume_diag_zero hij
    -- Exact measurability of tickCount A (clock' e t) via indicator sums over all subsets!
    have hm_card (a : E' l) : Measurable (fun t : Fin n → ℝ => (clock' e t a).card) := by
      let I := Finset.univ.filter fun i : Fin n => e i = a
      have hm_ge (k : ℕ) : MeasurableSet {t : Fin n → ℝ | k ≤ (I.image t).card} := by
        have heq : {t : Fin n → ℝ | k ≤ (I.image t).card} =
            ⋃ S ∈ I.powersetCard k, ⋂ i ∈ S, ⋂ j ∈ S, ⋂ (_ : i ≠ j), {t : Fin n → ℝ | t i ≠ t j} := by
          ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_powersetCard]
          constructor
          · intro hk
            obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk
            have hex (v : ℝ) (hv : v ∈ T) : ∃ i ∈ I, t i = v :=
              Finset.mem_image.mp (hTsub hv)
            choose f hfI hft using fun v : T => hex v.val v.property
            let S : Finset (Fin n) := Finset.univ.image f
            have hSI : S ⊆ I := fun i hi => by
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi; exact hfI v
            have hfinj : Function.Injective f := fun v1 v2 heq' => Subtype.ext (by
              rw [← hft v1, ← hft v2, heq'])
            have hSc : S.card = k := by
              rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hTcard]
            refine ⟨S, ⟨hSI, hSc⟩, fun i hi j hj hij hteq => ?_⟩
            obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp hi
            obtain ⟨v2, _, rfl⟩ := Finset.mem_image.mp hj
            exact hij (congrArg f (Subtype.ext (by rw [← hft v1, ← hft v2, hteq])))
          · rintro ⟨S, ⟨hSI, hSc⟩, hne⟩
            have hinj : Set.InjOn t (S : Set (Fin n)) := fun i hi j hj hteq => by
              by_contra hij; exact hne i hi j hj hij hteq
            calc k = S.card := hSc.symm
              _ = (S.image t).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ (I.image t).card := Finset.card_le_card (Finset.image_subset_image hSI)
        rw [heq]
        refine Finset.measurableSet_biUnion _ fun S _ =>
          Finset.measurableSet_biInter _ fun i _ =>
            Finset.measurableSet_biInter _ fun j _ =>
              MeasurableSet.iInter fun _ =>
                (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).measurableSet
      refine measurable_to_countable' fun k => ?_
      have heq : (fun t : Fin n → ℝ => (clock' e t a).card) ⁻¹' {k} =
          {t | k ≤ (I.image t).card} \ {t | k + 1 ≤ (I.image t).card} := by
        ext t; change (I.image t).card = k ↔ k ≤ (I.image t).card ∧ ¬ k + 1 ≤ (I.image t).card; omega
      rw [heq]; exact (hm_ge k).diff (hm_ge (k + 1))
    have hm_tc : Measurable (fun t : Fin n → ℝ => tickCount A (clock' e t)) :=
      Finset.measurable_sum A fun a _ => hm_card a
    exact (measurable_of_countable (fun k : ℕ => C ^ k)).comp hm_tc

private lemma vol_Icc_const {n : ℕ} {lo hi : ℝ} (h : lo ≤ hi) :
    (volume : Measure (Fin n → ℝ)) (Set.Icc (fun _ : Fin n => lo) (fun _ => hi)) =
      ENNReal.ofReal ((hi - lo) ^ n) := by
  rw [Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr h)]

private lemma vol_bad_times_general (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} = 0 := by
  have h : {t : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ t i = t j} =
      ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {t : Fin n → ℝ | t i = t j} := by
    ext t; simp
  rw [h]
  exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => volume_diag_zero hij

private lemma vol_eq_const_zero (n : ℕ) (c : ℝ) :
    (volume : Measure (Fin n → ℝ)) {t : Fin n → ℝ | ∃ i : Fin n, t i = c} = 0 := by
  have h : {t : Fin n → ℝ | ∃ i : Fin n, t i = c} = ⋃ i : Fin n, {t : Fin n → ℝ | t i = c} := by
    ext t; simp
  rw [h]; exact measure_iUnion_null fun i => volume_hyperplane_zero i c

lemma integrable_pois_term {l n : ℕ} {A : Finset (E' l)} {lo hi : ℝ} (hlo : lo ≤ hi)
    {G : W' l → ℝ} (hG : PoisBd G) {e : Fin n → E' l} :
    IntegrableOn (fun t : Fin n → ℝ => G (clock' e t))
      (Set.Icc (fun _ : Fin n => lo) (fun _ => hi)) := by
  obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
  have hfin : (volume : Measure (Fin n → ℝ)) (Set.Icc (fun _ : Fin n => lo) (fun _ => hi)) ≠ ⊤ := by
    rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
  refine (integrableOn_const (C := B₀ * C ^ n) hfin).mono' (hmeas n e).aestronglyMeasurable ?_
  refine ae_restrict_of_ae (Filter.eventually_of_mem
    (compl_mem_ae_iff.mpr (vol_bad_times_general n)) fun t ht => ?_)
  have hinj : Function.Injective t := fun i j h => by by_contra hij; exact ht ⟨i, j, hij, h⟩
  have htc : tickCount Finset.univ (clock' e t) = n := by
    rw [tickCount_clock_of_inj Finset.univ e t hinj]; simp
  rw [Real.norm_eq_abs]; simpa only [htc] using hbd (clock' e t)

lemma poisEW_term_norm_le {l n : ℕ} {A : Finset (E' l)} {lo hi a : ℝ} (hlo : lo ≤ hi)
    {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (hC : 1 ≤ C) {G : W' l → ℝ}
    (hbd : ∀ w, |G w| ≤ B₀ * C ^ tickCount Finset.univ w)
    (hmeas : ∀ m (e : Fin m → E' l), Measurable (fun t => G (clock' e t))) :
    ‖(a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0‖ ≤
    B₀ * (|a| / 2 * C * (A.card : ℝ) * (hi - lo)) ^ n / (n.factorial : ℝ) := by
  rw [norm_mul, norm_div, norm_pow]
  simp only [Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num, Nat.abs_cast]
  have hcard : (Finset.univ.filter fun e : Fin n → E' l => ∀ i, e i ∈ A).card = A.card ^ n := by
    let e' : {e : Fin n → E' l // ∀ i, e i ∈ A} ≃ (Fin n → {x : E' l // x ∈ A}) :=
      { toFun := fun f i => ⟨f.val i, f.property i⟩
        invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hsum : |∑ e : Fin n → E' l,
      if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0| ≤
      (A.card : ℝ) ^ n * (B₀ * C ^ n * (hi - lo) ^ n) := by
    calc _ ≤ ∑ e : Fin n → E' l,
            |if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Fin n → E' l, if ∀ i, e i ∈ A then B₀ * C ^ n * (hi - lo) ^ n else 0 := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases he : ∀ i, e i ∈ A
          · rw [ite_eq_left he, ite_eq_left he]
            have h1 := MeasureTheory.norm_integral_le_integral_norm
              (f := fun t : Fin n → ℝ => G (clock' e t))
              (μ := volume.restrict (Set.Icc (fun _ : Fin n => lo) (fun _ => hi)))
            rw [Real.norm_eq_abs] at h1
            have hint := integrable_pois_term (A := A) hlo ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ (e := e)
            have hfin : (volume : Measure (Fin n → ℝ)) (Set.Icc (fun _ : Fin n => lo) (fun _ => hi)) ≠ ⊤ := by
              rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
            have h2 := MeasureTheory.integral_mono_ae hint.norm (integrableOn_const (C := B₀ * C ^ n) hfin)
              (ae_restrict_of_ae (Filter.eventually_of_mem
                (compl_mem_ae_iff.mpr (vol_bad_times_general n)) fun t ht => by
                  have hinj : Function.Injective t := fun i j h => by by_contra hij; exact ht ⟨i, j, hij, h⟩
                  have htc : tickCount Finset.univ (clock' e t) = n := by
                    rw [tickCount_clock_of_inj Finset.univ e t hinj]; simp
                  change ‖G (clock' e t)‖ ≤ _
                  rw [Real.norm_eq_abs]; simpa only [htc] using hbd (clock' e t)))
            refine (h1.trans h2).trans_eq ?_
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
              vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity)]; ring
          · rw [ite_eq_right he, ite_eq_right he, abs_zero]
      _ = (A.card : ℝ) ^ n * (B₀ * C ^ n * (hi - lo) ^ n) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; rfl
  calc (|a| / 2) ^ n / (n.factorial : ℝ) * |∑ e, _|
      ≤ (|a| / 2) ^ n / (n.factorial : ℝ) * ((A.card : ℝ) ^ n * (B₀ * C ^ n * (hi - lo) ^ n)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B₀ * (|a| / 2 * C * (A.card : ℝ) * (hi - lo)) ^ n / (n.factorial : ℝ) := by
        simp only [mul_pow]; ring

lemma poisEW_summable {l : ℕ} {A : Finset (E' l)} {lo hi a : ℝ} (hlo : lo ≤ hi)
    {G : W' l → ℝ} (hG : PoisBd G) :
    Summable (fun n : ℕ => (a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
      if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0) := by
  obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
  have hmaj : Summable fun n : ℕ => B₀ * (|a| / 2 * C * (A.card : ℝ) * (hi - lo)) ^ n / (n.factorial : ℝ) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (|a| / 2 * C * (A.card : ℝ) * (hi - lo))).mul_left B₀
  exact Summable.of_norm_bounded hmaj fun n => poisEW_term_norm_le hlo hB₀ hC hbd hmeas

lemma poisEW_abs_le {l : ℕ} {A : Finset (E' l)} {lo hi a : ℝ} (hlo : lo ≤ hi)
    {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (hC : 1 ≤ C) {G : W' l → ℝ}
    (hbd : ∀ w, |G w| ≤ B₀ * C ^ tickCount Finset.univ w)
    (hmeas : ∀ m (e : Fin m → E' l), Measurable (fun t => G (clock' e t))) :
    |poisEW A lo hi a G| ≤ B₀ * Real.exp (|a| / 2 * C * (A.card : ℝ) * (hi - lo)) := by
  have hmaj : Summable fun n : ℕ => B₀ * (|a| / 2 * C * (A.card : ℝ) * (hi - lo)) ^ n / (n.factorial : ℝ) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (|a| / 2 * C * (A.card : ℝ) * (hi - lo))).mul_left B₀
  have hs := poisEW_summable (A := A) (a := a) hlo ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩
  calc |poisEW A lo hi a G|
      = ‖poisEW A lo hi a G‖ := rfl
    _ ≤ ∑' n : ℕ, ‖(a / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E' l,
          if ∀ i, e i ∈ A then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, B₀ * (|a| / 2 * C * (A.card : ℝ) * (hi - lo)) ^ n / (n.factorial : ℝ) :=
        hs.norm.tsum_le_tsum (fun n => poisEW_term_norm_le hlo hB₀ hC hbd hmeas) hmaj
    _ = B₀ * Real.exp (|a| / 2 * C * (A.card : ℝ) * (hi - lo)) := by
        simp_rw [mul_div_assoc]; rw [tsum_mul_left, Real.exp_eq_exp_ℝ]; congr 1
        exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _).symm

lemma poisEW_empty {l : ℕ} {lo hi a : ℝ} (hlo : lo ≤ hi) (G : W' l → ℝ) :
    poisEW (∅ : Finset (E' l)) lo hi a G = G (fun _ => ∅) := by
  dsimp [poisEW]
  rw [tsum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    have hvac : ∀ i : Fin 0, (default : Fin 0 → E' l) i ∈ (∅ : Finset (E' l)) := fun i => i.elim0
    have hif : (if ∀ i : Fin 0, (default : Fin 0 → E' l) i ∈ (∅ : Finset (E' l)) then
        ∫ t in Set.Icc (fun _ : Fin 0 => lo) (fun _ => hi), G (clock' default t) else 0) =
      ∫ t in Set.Icc (fun _ : Fin 0 => lo) (fun _ => hi), G (clock' default t) :=
      ite_eq_left hvac
    calc (if ∀ i : Fin 0, (default : Fin 0 → E' l) i ∈ (∅ : Finset (E' l)) then
            ∫ t in Set.Icc (fun _ : Fin 0 => lo) (fun _ => hi), G (clock' default t) else 0)
        = ∫ t in Set.Icc (fun _ : Fin 0 => lo) (fun _ => hi), G (clock' default t) := by
          convert hif
      _ = G (fun _ => ∅) := by
          have hconst : (fun t : Fin 0 → ℝ => G (clock' default t)) = fun _ => G (fun _ => ∅) :=
            funext fun t => congrArg G (clock'_eq_empty_zero default t)
          rw [hconst, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            vol_Icc_const hlo]; simp
  · intro n hn
    have hne : ∀ e : Fin n → E' l, ¬ ∀ i, e i ∈ (∅ : Finset (E' l)) := fun e h => by
      have := h ⟨0, Nat.pos_of_ne_zero hn⟩; simp at this
    have hsz : ∑ e : Fin n → E' l,
        (if ∀ i, e i ∈ (∅ : Finset (E' l)) then
          ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0) = 0 :=
      Finset.sum_eq_zero fun e _ => ite_eq_right (hne e)
    rw [hsz, mul_zero]

lemma poisEW_univ {l : ℕ} (a b : ℝ) (F : W' l → ℝ) :
    raw' l a b F = poisEW Finset.univ 0 1 a (fun w => wt' b w * F w) := by
  dsimp [raw', poisEW]
  exact tsum_congr fun n => congrArg _ (Finset.sum_congr rfl fun e _ => by
    simp only [Finset.mem_univ, implies_true, ↓reduceIte]; rfl)

lemma poisEW_zero_term_le {l : ℕ} {A : Finset (E' l)} {lo hi a : ℝ}
    (hlo : lo ≤ hi) (ha : 0 ≤ a) {G : W' l → ℝ} (hG : PoisBd G) (hnn : ∀ w, 0 ≤ G w) :
    G (fun _ => ∅) ≤ poisEW A lo hi a G := by
  have hs := poisEW_summable (A := A) (a := a) hlo hG
  have h0 := hs.le_tsum 0 (fun n _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => hnn _
    · exact le_rfl))
  have hpos : G (fun _ => ∅) ≤
      (a / 2) ^ 0 / ↑(Nat.factorial 0) * ∑ e : Fin 0 → E' l,
        if ∀ i : Fin 0, e i ∈ A then
          ∫ t in Set.Icc (fun _ : Fin 0 => lo) (fun _ => hi), G (clock' e t) else 0 := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    have hvac : ∀ i : Fin 0, (default : Fin 0 → E' l) i ∈ A := fun i => i.elim0
    simp only [IsEmpty.forall_iff, ↓reduceIte]
    simp_rw [clock'_eq_empty_zero]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      vol_Icc_const hlo]; simp
  dsimp only [poisEW]
  exact hpos.trans (by convert h0)

lemma poisEW_mono {l : ℕ} {A : Finset (E' l)} {lo hi a : ℝ}
    (hlo : lo ≤ hi) (ha : 0 ≤ a) {G1 G2 : W' l → ℝ}
    (h1 : PoisBd G1) (h2 : PoisBd G2) (hle : ∀ w, G1 w ≤ G2 w) :
    poisEW A lo hi a G1 ≤ poisEW A lo hi a G2 := by
  refine (poisEW_summable (A := A) (a := a) hlo h1).tsum_le_tsum (fun n => ?_)
    (poisEW_summable (A := A) (a := a) hlo h2)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
  by_cases he : ∀ i, e i ∈ A
  · rw [ite_eq_left he, ite_eq_left he]
    exact MeasureTheory.setIntegral_mono_on (integrable_pois_term (A := A) hlo h1)
      (integrable_pois_term (A := A) hlo h2) measurableSet_Icc fun _ _ => hle _
  · rw [ite_eq_right he, ite_eq_right he]

lemma poisEW_nonneg {l : ℕ} {A : Finset (E' l)} {lo hi a : ℝ}
    (hlo : lo ≤ hi) (ha : 0 ≤ a) {G : W' l → ℝ} (hnn : ∀ w, 0 ≤ G w) :
    0 ≤ poisEW A lo hi a G :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by
    split_ifs
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => hnn _
    · exact le_rfl)

lemma poisEW_mul_const {l : ℕ} {A : Finset (E' l)} {lo hi a c : ℝ} (G : W' l → ℝ) :
    poisEW A lo hi a (fun w => c * G w) = c * poisEW A lo hi a G := by
  dsimp [poisEW]; rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (∑ e : Fin n → E' l, if ∀ i, e i ∈ A then
      ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), c * G (clock' e t) else 0) =
    c * ∑ e : Fin n → E' l, if ∀ i, e i ∈ A then
      ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [MeasureTheory.integral_const_mul]
    · ring
  rw [this]; ring

lemma poisEW_congr_supp {l : ℕ} {A : Finset (E' l)} {lo hi a : ℝ} {G1 G2 : W' l → ℝ}
    (h : ∀ w, (∀ e, e ∉ A → w e = ∅) → G1 w = G2 w) :
    poisEW A lo hi a G1 = poisEW A lo hi a G2 := by
  dsimp [poisEW]; refine tsum_congr fun n => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  by_cases he : ∀ i, e i ∈ A
  · rw [ite_eq_left he, ite_eq_left he]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => h _ (clock'_support he t)
  · rw [ite_eq_right he, ite_eq_right he]

lemma poisEW_inner_bd {l : ℕ} (B : Finset (E' l))
    {lo hi a : ℝ} (hlo : lo ≤ hi) {G : W' l → ℝ} (hG : PoisBd G) :
    PoisBd (fun w1 => poisEW B lo hi a (fun w2 => G (mergeW w1 w2))) := by
  obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
  have hbd_pair (w1 w2 : W' l) :
      |G (mergeW w1 w2)| ≤ (B₀ * C ^ tickCount Finset.univ w1) * C ^ tickCount Finset.univ w2 := by
    refine (hbd (mergeW w1 w2)).trans ?_
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (tickCount_mergeW_le Finset.univ w1 w2)) hB₀
  have hmeas_w1 (w1 : W' l) (m : ℕ) (e2 : Fin m → E' l) :
      Measurable (fun t2 : Fin m → ℝ => G (mergeW w1 (clock' e2 t2))) := by
    -- Only called via PoisBd for w1 = clock' e1 t1; handle general w1 using the fact that
    -- w1 is finite on univ! Build e1 from w1.
    let L := (Finset.univ : Finset (E' l)).biUnion (fun e => (w1 e).image fun t => (e, t))
    let e1 : Fin L.card → E' l := fun i => (L.equivFin.symm i).val.1
    let t1 : Fin L.card → ℝ := fun i => (L.equivFin.symm i).val.2
    have hw1 : w1 = clock' e1 t1 := by
      funext a; ext u
      simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hu
        have hm : (a, u) ∈ L := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
        exact ⟨L.equivFin ⟨(a, u), hm⟩, by simp [e1], by simp [t1]⟩
      · rintro ⟨i, hi, rfl⟩
        have hm := (L.equivFin.symm i).property
        obtain ⟨a', _, ha'⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp ha'
        have ha1 : a' = a := (congrArg Prod.fst heq).trans hi
        have hu1 : u' = t1 i := congrArg Prod.snd heq
        subst ha1; subst hu1; exact hu'
    rw [hw1]
    have : (fun t2 : Fin m → ℝ => G (mergeW (clock' e1 t1) (clock' e2 t2))) =
        fun t2 => G (clock' (Fin.append e1 e2) (Fin.append t1 t2)) :=
      funext fun t2 => by rw [clock'_append]
    rw [this]
    have hcont : Continuous (fun t2 : Fin m → ℝ => Fin.append t1 t2) :=
      continuous_pi fun i => Fin.addCases
        (fun _ => by simpa only [Fin.append_left] using continuous_const)
        (fun j => by simpa only [Fin.append_right] using continuous_apply j) i
    exact (hmeas (L.card + m) (Fin.append e1 e2)).comp hcont.measurable
  refine ⟨⟨B₀ * Real.exp (|a| / 2 * C * (B.card : ℝ) * (hi - lo)), C, by positivity, hC, fun w1 => ?_⟩, ?_⟩
  · have h1 := poisEW_abs_le (A := B) (a := a) hlo (B₀ := B₀ * C ^ tickCount Finset.univ w1) (C := C)
      (by positivity) hC (hbd_pair w1) (hmeas_w1 w1)
    linarith
  · intro n1 e1
    have hs_pt (t1 : Fin n1 → ℝ) := poisEW_summable (A := B) (a := a) hlo
      (G := fun w2 => G (mergeW (clock' e1 t1) w2))
      ⟨⟨B₀ * C ^ tickCount Finset.univ (clock' e1 t1), C, by positivity, hC, hbd_pair (clock' e1 t1)⟩,
       hmeas_w1 (clock' e1 t1)⟩
    refine measurable_of_tendsto_metrizable (f := fun N t1 => ∑ n ∈ Finset.range N,
      (a / 2) ^ n / (n.factorial : ℝ) * ∑ e2 : Fin n → E' l,
        if ∀ i, e2 i ∈ B then ∫ t2 in Set.Icc (fun _ : Fin n => lo) (fun _ => hi),
          G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0) (fun N => ?_)
      (tendsto_pi_nhds.mpr fun t1 => (hs_pt t1).hasSum.tendsto_sum_nat)
    refine Finset.measurable_sum _ fun n _ => Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun e2 _ => ?_
    by_cases he2 : ∀ i, e2 i ∈ B
    · simp_rw [ite_eq_left he2]
      have hjm : Measurable (fun p : (Fin n1 → ℝ) × (Fin n → ℝ) =>
          G (mergeW (clock' e1 p.1) (clock' e2 p.2))) := by
        have : (fun p : (Fin n1 → ℝ) × (Fin n → ℝ) => G (mergeW (clock' e1 p.1) (clock' e2 p.2))) =
            fun p => G (clock' (Fin.append e1 e2) (Fin.append p.1 p.2)) :=
          funext fun p => by rw [clock'_append]
        rw [this]
        have hcont : Continuous (fun p : (Fin n1 → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2) :=
          continuous_pi fun i => by
            induction i using Fin.addCases with
            | left j =>
              have hfun : (fun p : (Fin n1 → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2 (Fin.castAdd n j)) =
                  fun p => p.1 j := funext fun p => Fin.append_left p.1 p.2 j
              rw [hfun]; exact (continuous_apply j).comp continuous_fst
            | right j =>
              have hfun : (fun p : (Fin n1 → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2 (Fin.natAdd n1 j)) =
                  fun p => p.2 j := funext fun p => Fin.append_right p.1 p.2 j
              rw [hfun]; exact (continuous_apply j).comp continuous_snd
        exact (hmeas (n1 + n) (Fin.append e1 e2)).comp hcont.measurable
      exact hjm.stronglyMeasurable.integral_prod_right.measurable
    · simp_rw [ite_eq_right he2]; exact measurable_const

lemma card_subtype_not_mem {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
  have hc : Fintype.card {x : Fin n // x ∉ S} = Sᶜ.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.val, Finset.mem_compl.mpr x.property⟩
        invFun := fun x => ⟨x.val, Finset.mem_compl.mp x.property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [hc, Finset.card_compl, Fintype.card_fin]

-- Measure-preserving split of `Fin n → ℝ` into `S` and `Sᶜ`
def splitFinEquiv {n n1 n2 : ℕ} (S : Finset (Fin n)) (h1 : S.card = n1) (h2 : Sᶜ.card = n2) :
    Fin n ≃ Fin n1 ⊕ Fin n2 :=
  (Equiv.sumCompl (· ∈ S)).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h1))
      (Fintype.equivFinOfCardEq (by rw [card_subtype_not_mem, ← h2, Finset.card_compl, Fintype.card_fin])))

def splitTimeEquiv {n n1 n2 : ℕ} (eS : Fin n ≃ Fin n1 ⊕ Fin n2) :
    (Fin n → ℝ) ≃ᵐ (Fin n1 → ℝ) × (Fin n2 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n1 ⊕ Fin n2 => ℝ) eS).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n1 ⊕ Fin n2 => ℝ))

lemma splitTimeEquiv_mp {n n1 n2 : ℕ} (eS : Fin n ≃ Fin n1 ⊕ Fin n2) :
    MeasurePreserving (splitTimeEquiv eS)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      ((Measure.pi fun _ : Fin n1 => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin n2 => (volume : Measure ℝ))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n1 ⊕ Fin n2 => ℝ) eS)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin n1 ⊕ Fin n2 => (volume : Measure ℝ)) := by
    refine ⟨(MeasurableEquiv.piCongrLeft _ eS).measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [(MeasurableEquiv.piCongrLeft _ eS).map_apply, MeasurableEquiv.coe_piCongrLeft eS,
      Equiv.piCongrLeft_preimage_univ_pi, Measure.pi_pi, eS.prod_comp (fun i => volume (s i))]
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n1 ⊕ Fin n2 => ℝ))
      (Measure.pi fun _ : Fin n1 ⊕ Fin n2 => (volume : Measure ℝ))
      ((Measure.pi fun _ : Fin n1 => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin n2 => (volume : Measure ℝ))) := by
    refine MeasurePreserving.symm (MeasurableEquiv.sumPiEquivProdPi _).symm
      ⟨(MeasurableEquiv.sumPiEquivProdPi _).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [(MeasurableEquiv.sumPiEquivProdPi _).symm.map_apply]
    have hpre : (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n1 ⊕ Fin n2 => ℝ)).symm ⁻¹'
        Set.univ.pi s =
        (Set.univ.pi fun i : Fin n1 => s (Sum.inl i)) ×ˢ
        (Set.univ.pi fun j : Fin n2 => s (Sum.inr j)) := by
      ext ⟨f1, f2⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        forall_true_left, Sum.forall]
      rfl
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  exact h1.trans h2

lemma clock'_split {l n n1 n2 : ℕ} (eS : Fin n ≃ Fin n1 ⊕ Fin n2)
    (e : Fin n → E' l) (t : Fin n → ℝ) :
    clock' e t =
      mergeW (clock' (fun i => e (eS.symm (Sum.inl i))) (splitTimeEquiv eS t).1)
             (clock' (fun j => e (eS.symm (Sum.inr j))) (splitTimeEquiv eS t).2) := by
  have ht1 (i : Fin n1) : (splitTimeEquiv eS t).1 i = t (eS.symm (Sum.inl i)) := by
    change Equiv.piCongrLeft (fun _ : Fin n1 ⊕ Fin n2 => ℝ) eS t (Sum.inl i) = _
    rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
  have ht2 (j : Fin n2) : (splitTimeEquiv eS t).2 j = t (eS.symm (Sum.inr j)) := by
    change Equiv.piCongrLeft (fun _ : Fin n1 ⊕ Fin n2 => ℝ) eS t (Sum.inr j) = _
    rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
  funext a; ext u
  simp only [clock', mergeW, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, ht1, ht2]
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases hs : eS k with
    | inl i => left; exact ⟨i, by simpa [show eS.symm (Sum.inl i) = k by rw [← hs, Equiv.symm_apply_apply]] using hk,
        by simp [show eS.symm (Sum.inl i) = k by rw [← hs, Equiv.symm_apply_apply]]⟩
    | inr j => right; exact ⟨j, by simpa [show eS.symm (Sum.inr j) = k by rw [← hs, Equiv.symm_apply_apply]] using hk,
        by simp [show eS.symm (Sum.inr j) = k by rw [← hs, Equiv.symm_apply_apply]]⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨eS.symm (Sum.inl i), hi, rfl⟩
    · exact ⟨eS.symm (Sum.inr j), hj, rfl⟩

lemma split_integral_box {l n n1 n2 : ℕ} (eS : Fin n ≃ Fin n1 ⊕ Fin n2)
    (e : Fin n → E' l) {lo1 hi1 lo2 hi2 : ℝ} (h1 : lo1 ≤ hi1) (h2 : lo2 ≤ hi2)
    {G : W' l → ℝ} (hG : PoisBd G) :
    ∫ t in (splitTimeEquiv eS) ⁻¹'
        (Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1) ×ˢ
         Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2)), G (clock' e t) =
      ∫ t1 in Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1),
        ∫ t2 in Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2),
          G (mergeW (clock' (fun i => e (eS.symm (Sum.inl i))) t1)
                    (clock' (fun j => e (eS.symm (Sum.inr j))) t2)) := by
  let e1 : Fin n1 → E' l := fun i => e (eS.symm (Sum.inl i))
  let e2 : Fin n2 → E' l := fun j => e (eS.symm (Sum.inr j))
  let f : (Fin n1 → ℝ) × (Fin n2 → ℝ) → ℝ := fun p => G (mergeW (clock' e1 p.1) (clock' e2 p.2))
  have hmp := splitTimeEquiv_mp eS
  have hset := hmp.setIntegral_preimage_emb (splitTimeEquiv eS).measurableEmbedding f
    (Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1) ×ˢ
     Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2))
  have hlhs : ∫ t in (splitTimeEquiv eS) ⁻¹'
      (Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1) ×ˢ
       Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2)), G (clock' e t) =
    ∫ t in (splitTimeEquiv eS) ⁻¹'
      (Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1) ×ˢ
       Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2)), f (splitTimeEquiv eS t) :=
    MeasureTheory.setIntegral_congr_fun ((splitTimeEquiv eS).measurable (measurableSet_Icc.prod measurableSet_Icc))
      fun t _ => by dsimp [f, e1, e2]; exact congrArg G (clock'_split eS e t)
  rw [hlhs]
  change ∫ t in (splitTimeEquiv eS) ⁻¹'
      (Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1) ×ˢ
       Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2)), f (splitTimeEquiv eS t) ∂
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) =
    ∫ t1 in Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1),
      ∫ t2 in Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2),
        G (mergeW (clock' e1 t1) (clock' e2 t2))
  rw [hset]
  have hint_p : IntegrableOn f
      (Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1) ×ˢ
       Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2))
      ((Measure.pi fun _ : Fin n1 => (volume : Measure ℝ)).prod
       (Measure.pi fun _ : Fin n2 => (volume : Measure ℝ))) := by
    obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
    have hf_meas : Measurable f := by
      have : f = fun p => G (clock' (Fin.append e1 e2) (Fin.append p.1 p.2)) :=
        funext fun p => by dsimp [f]; rw [clock'_append]
      rw [this]
      have hcont : Continuous (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2) :=
        continuous_pi fun i => by
          induction i using Fin.addCases with
          | left j =>
            have hfun : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.castAdd n2 j)) =
                fun p => p.1 j := funext fun p => Fin.append_left p.1 p.2 j
            rw [hfun]; exact (continuous_apply j).comp continuous_fst
          | right j =>
            have hfun : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.natAdd n1 j)) =
                fun p => p.2 j := funext fun p => Fin.append_right p.1 p.2 j
            rw [hfun]; exact (continuous_apply j).comp continuous_snd
      exact (hmeas (n1 + n2) (Fin.append e1 e2)).comp hcont.measurable
    have hfin : ((Measure.pi fun _ : Fin n1 => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin n2 => (volume : Measure ℝ)))
        (Set.Icc (fun _ : Fin n1 => lo1) (fun _ => hi1) ×ˢ
         Set.Icc (fun _ : Fin n2 => lo2) (fun _ => hi2)) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top
        (by change (volume : Measure (Fin n1 → ℝ)) _ ≠ ⊤; rw [vol_Icc_const h1]; exact ENNReal.ofReal_ne_top)
        (by change (volume : Measure (Fin n2 → ℝ)) _ ≠ ⊤; rw [vol_Icc_const h2]; exact ENNReal.ofReal_ne_top)
    have hnull_eq : ((Measure.pi fun _ : Fin n1 => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin n2 => (volume : Measure ℝ)))
        {p | ∃ i j : Fin (n1 + n2), i ≠ j ∧ Fin.append p.1 p.2 i = Fin.append p.1 p.2 j} = 0 := by
      have hpre_eq : {p : (Fin n1 → ℝ) × (Fin n2 → ℝ) | ∃ i j : Fin (n1 + n2), i ≠ j ∧
          Fin.append p.1 p.2 i = Fin.append p.1 p.2 j} =
          (splitTimeEquiv eS) '' {t | ∃ i j : Fin n, i ≠ j ∧ t i = t j} := by
        -- Simpler: use hmp.symm!
        ext p; simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · intro ⟨i, j, hij, heq⟩
          refine ⟨(splitTimeEquiv eS).symm p, ?_, (splitTimeEquiv eS).apply_symm_apply p⟩
          let eFin : Fin (n1 + n2) ≃ Fin n := finSumFinEquiv.symm.trans eS.symm
          refine ⟨eFin i, eFin j, fun h => hij (eFin.injective h), ?_⟩
          have hval (k : Fin (n1 + n2)) : ((splitTimeEquiv eS).symm p) (eFin k) = Fin.append p.1 p.2 k := by
            refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) k
            · have he1 : eFin (Fin.castAdd n2 i1) = eS.symm (Sum.inl i1) := by simp [eFin]
              rw [he1]; simp only [Fin.append_left]
              have h := congrFun (congrArg Prod.fst ((splitTimeEquiv eS).apply_symm_apply p)) i1
              dsimp only [splitTimeEquiv, MeasurableEquiv.trans_apply,
                MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft] at h
              change Equiv.piCongrLeft (fun _ : Fin n1 ⊕ Fin n2 => ℝ) eS ((splitTimeEquiv eS).symm p) (Sum.inl i1) = p.1 i1 at h
              rw [Equiv.piCongrLeft_apply_eq_cast] at h
              exact h
            · have he2 : eFin (Fin.natAdd n1 i2) = eS.symm (Sum.inr i2) := by simp [eFin]
              rw [he2]; simp only [Fin.append_right]
              have h := congrFun (congrArg Prod.snd ((splitTimeEquiv eS).apply_symm_apply p)) i2
              dsimp only [splitTimeEquiv, MeasurableEquiv.trans_apply,
                MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft] at h
              change Equiv.piCongrLeft (fun _ : Fin n1 ⊕ Fin n2 => ℝ) eS ((splitTimeEquiv eS).symm p) (Sum.inr i2) = p.2 i2 at h
              rw [Equiv.piCongrLeft_apply_eq_cast] at h
              exact h
          rw [hval, hval, heq]
        · rintro ⟨t, ⟨i, j, hij, heq⟩, rfl⟩
          let eFin : Fin (n1 + n2) ≃ Fin n := finSumFinEquiv.symm.trans eS.symm
          refine ⟨eFin.symm i, eFin.symm j, fun h => hij (eFin.symm.injective h), ?_⟩
          have hval (k : Fin (n1 + n2)) :
              Fin.append (splitTimeEquiv eS t).1 (splitTimeEquiv eS t).2 k = t (eFin k) := by
            refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) k
            · have : eFin (Fin.castAdd n2 i1) = eS.symm (Sum.inl i1) := by simp [eFin]
              rw [this]; simp only [Fin.append_left]
              change Equiv.piCongrLeft (fun _ => ℝ) eS t (Sum.inl i1) = _
              rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
            · have : eFin (Fin.natAdd n1 i2) = eS.symm (Sum.inr i2) := by simp [eFin]
              rw [this]; simp only [Fin.append_right]
              change Equiv.piCongrLeft (fun _ => ℝ) eS t (Sum.inr i2) = _
              rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
          rw [hval, hval, Equiv.apply_symm_apply, Equiv.apply_symm_apply, heq]
      rw [hpre_eq, show (splitTimeEquiv eS) '' _ = (splitTimeEquiv eS).symm ⁻¹' _ from by
        ext p; constructor
        · rintro ⟨t, ht, rfl⟩; simpa only [Set.mem_preimage, MeasurableEquiv.symm_apply_apply] using ht
        · intro hp; exact ⟨(splitTimeEquiv eS).symm p, hp, (splitTimeEquiv eS).apply_symm_apply p⟩]
      rw [(MeasurePreserving.symm (splitTimeEquiv eS) hmp).measure_preimage_emb (splitTimeEquiv eS).symm.measurableEmbedding]
      exact vol_bad_times_general n
    refine (integrableOn_const (C := B₀ * C ^ (n1 + n2)) hfin).mono' hf_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull_eq) fun p hp => ?_)
    have hinj : Function.Injective (Fin.append p.1 p.2) := fun i j h => by by_contra hij; exact hp ⟨i, j, hij, h⟩
    have htc : tickCount Finset.univ (mergeW (clock' e1 p.1) (clock' e2 p.2)) = n1 + n2 := by
      rw [← clock'_append, tickCount_clock_of_inj Finset.univ _ _ hinj]; simp
    change ‖G (mergeW (clock' e1 p.1) (clock' e2 p.2))‖ ≤ _
    rw [Real.norm_eq_abs]; exact (hbd _).trans_eq (by rw [htc])
  rw [MeasureTheory.setIntegral_prod f hint_p]; rfl

lemma tsum_antidiag_eq_tsum_prod (f : ℕ → ℕ → ℝ)
    (hsum : Summable (Function.uncurry f)) :
    ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k (n - k) = ∑' n1 : ℕ, ∑' n2 : ℕ, f n1 n2 := by
  let eA : (n : ℕ) × Fin (n + 1) ≃ ℕ × ℕ :=
    { toFun := fun p => (p.2.val, p.1 - p.2.val)
      invFun := fun q => ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩⟩ => by
        dsimp only
        have hn : k + (n - k) = n := Nat.add_sub_cancel' (Nat.le_of_lt_succ hk)
        refine Sigma.ext hn ?_
        exact (Fin.heq_ext_iff (by dsimp only; rw [hn])).mpr rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (Nat.add_sub_cancel_left a b) }
  have heq : ∑' c : (n : ℕ) × Fin (n + 1), f c.2.val (c.1 - c.2.val) = ∑' b : ℕ × ℕ, f b.1 b.2 :=
    eA.tsum_eq (Function.uncurry f)
  have hs1 : Summable (fun p : (n : ℕ) × Fin (n + 1) => f p.2.val (p.1 - p.2.val)) :=
    eA.summable_iff.mpr hsum
  rw [hs1.tsum_sigma' (fun _ => Summable.of_finite)] at heq
  have hp : ∑' b : ℕ × ℕ, f b.1 b.2 = ∑' n1 : ℕ, ∑' n2 : ℕ, f n1 n2 := hsum.tsum_prod
  rw [hp] at heq
  rw [← heq]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k => f k (n - k))]

lemma int_fsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_fsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (int_fsum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma poisEW_union_edge {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {lo hi a : ℝ} (hlo : lo ≤ hi) (ha : 0 ≤ a) {G : W' l → ℝ} (hG : PoisBd G) :
    poisEW (A ∪ B) lo hi a G =
      poisEW A lo hi a (fun w1 => poisEW B lo hi a (fun w2 => G (mergeW w1 w2))) := by
  let f (n1 n2 : ℕ) : ℝ :=
    ((a / 2) ^ n1 / (n1.factorial : ℝ)) * ((a / 2) ^ n2 / (n2.factorial : ℝ)) *
      ∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
        if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
          ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2))
        else 0
  have hf_sum : Summable (Function.uncurry f) := by
    obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
    have hm1 : Summable fun n1 : ℕ => (|a| / 2 * C * (A.card : ℝ) * (hi - lo)) ^ n1 / (n1.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    have hm2 : Summable fun n2 : ℕ => (|a| / 2 * C * (B.card : ℝ) * (hi - lo)) ^ n2 / (n2.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ =>
      B₀ * ((|a| / 2 * C * (A.card : ℝ) * (hi - lo)) ^ p.1 / (p.1.factorial : ℝ)) *
           ((|a| / 2 * C * (B.card : ℝ) * (hi - lo)) ^ p.2 / (p.2.factorial : ℝ))) ?_ fun ⟨n1, n2⟩ => ?_
    · simpa [mul_assoc] using (hm1.mul_of_nonneg hm2 (fun _ => by positivity) (fun _ => by positivity)).mul_left B₀
    · dsimp [Function.uncurry, f]
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, show |(2 : ℝ)| = 2 by norm_num,
        Nat.abs_cast]
      have hcardA : (Finset.univ.filter fun e1 : Fin n1 → E' l => ∀ i, e1 i ∈ A).card = A.card ^ n1 := by
        let e' : {e : Fin n1 → E' l // ∀ i, e i ∈ A} ≃ (Fin n1 → {x : E' l // x ∈ A}) :=
          { toFun := fun f i => ⟨f.val i, f.property i⟩, invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      have hcardB : (Finset.univ.filter fun e2 : Fin n2 → E' l => ∀ j, e2 j ∈ B).card = B.card ^ n2 := by
        let e' : {e : Fin n2 → E' l // ∀ j, e j ∈ B} ≃ (Fin n2 → {x : E' l // x ∈ B}) :=
          { toFun := fun f i => ⟨f.val i, f.property i⟩, invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      have hint_bd (e1 : Fin n1 → E' l) (e2 : Fin n2 → E' l) :
          |∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2))| ≤
          B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n1 * (hi - lo) ^ n2 := by
        have hinner_bd (t1 : Fin n1 → ℝ) (ht1 : Function.Injective t1) :
            |∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2))| ≤
            B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2 := by
          have h1 := MeasureTheory.norm_integral_le_integral_norm
            (f := fun t2 : Fin n2 → ℝ => G (mergeW (clock' e1 t1) (clock' e2 t2)))
            (μ := volume.restrict (Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi)))
          rw [Real.norm_eq_abs] at h1
          have hfin2 : (volume : Measure (Fin n2 → ℝ)) (Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi)) ≠ ⊤ := by
            rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
          have hG2 : PoisBd (fun w2 => G (mergeW (clock' e1 t1) w2)) :=
            ⟨⟨B₀ * C ^ n1, C, by positivity, hC, fun w2 => by
              refine (hbd _).trans ?_
              have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                rw [tickCount_clock_of_inj Finset.univ e1 t1 ht1]; simp
              rw [mul_assoc, ← pow_add]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) w2; omega)) hB₀⟩,
             fun m e2' => by
               have : (fun t2 => G (mergeW (clock' e1 t1) (clock' e2' t2))) =
                   fun t2 => G (clock' (Fin.append e1 e2') (Fin.append t1 t2)) :=
                 funext fun t2 => by rw [clock'_append]
               rw [this]
               exact (hmeas _ _).comp (continuous_pi fun i => by
                 induction i using Fin.addCases with
                 | left _ => simpa only [Fin.append_left] using continuous_const
                 | right j => simpa only [Fin.append_right] using continuous_apply j).measurable⟩
          have hint2 := integrable_pois_term (A := B) hlo hG2 (e := e2)
          have h2 := MeasureTheory.integral_mono_ae hint2.norm (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2) hfin2)
            (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n2)) fun t2 ht2 => by
              have hinj2 : Function.Injective t2 := fun i j h => by by_contra hij; exact ht2 ⟨i, j, hij, h⟩
              have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                rw [tickCount_clock_of_inj Finset.univ e1 t1 ht1]; simp
              have htc2 : tickCount Finset.univ (clock' e2 t2) = n2 := by
                rw [tickCount_clock_of_inj Finset.univ e2 t2 hinj2]; simp
              change ‖G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ _
              rw [Real.norm_eq_abs]; refine (hbd _).trans ?_
              rw [mul_assoc, ← pow_add]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) (clock' e2 t2); omega)) hB₀))
          refine (h1.trans h2).trans_eq ?_
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity)]; ring
        have h1 := MeasureTheory.norm_integral_le_integral_norm
          (f := fun t1 : Fin n1 → ℝ => ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
            G (mergeW (clock' e1 t1) (clock' e2 t2)))
          (μ := volume.restrict (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)))
        rw [Real.norm_eq_abs] at h1
        have hfin1 : (volume : Measure (Fin n1 → ℝ)) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)) ≠ ⊤ := by
          rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
        have hjm : Measurable (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) =>
            G (mergeW (clock' e1 p.1) (clock' e2 p.2))) := by
          have : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => G (mergeW (clock' e1 p.1) (clock' e2 p.2))) =
              fun p => G (clock' (Fin.append e1 e2) (Fin.append p.1 p.2)) :=
            funext fun p => by rw [clock'_append]
          rw [this]
          exact (hmeas _ _).comp (continuous_pi fun i => by
            induction i using Fin.addCases with
            | left j =>
              have hfun : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.castAdd n2 j)) =
                  fun p => p.1 j := funext fun p => Fin.append_left p.1 p.2 j
              rw [hfun]; exact (continuous_apply j).comp continuous_fst
            | right j =>
              have hfun : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.natAdd n1 j)) =
                  fun p => p.2 j := funext fun p => Fin.append_right p.1 p.2 j
              rw [hfun]; exact (continuous_apply j).comp continuous_snd).measurable
        have hae1 : ∀ᵐ t1 ∂volume.restrict (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)),
            ‖∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2 :=
          ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n1))
            fun t1 ht1 => hinner_bd t1 (fun i j h => by by_contra hij; exact ht1 ⟨i, j, hij, h⟩))
        have hint1 : IntegrableOn (fun t1 => ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
            G (mergeW (clock' e1 t1) (clock' e2 t2))) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)) :=
          (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2) hfin1).mono'
            hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable hae1
        have h2 := MeasureTheory.integral_mono_ae hint1.norm
          (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2) hfin1)
          (hae1.mono fun _ ht => by dsimp only; exact ht)
        refine (h1.trans h2).trans_eq ?_
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
          vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity)]; ring
      have hsum_bd : |∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
          if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
            ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
              ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0| ≤
          (A.card : ℝ) ^ n1 * (B.card : ℝ) ^ n2 * (B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n1 * (hi - lo) ^ n2) := by
        calc _ ≤ ∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
                if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
                  B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n1 * (hi - lo) ^ n2 else 0 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e1 _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e2 _ => ?_)
              split_ifs
              · exact hint_bd e1 e2
              · simp
          _ = ∑ e1 ∈ Finset.univ.filter (fun e1 : Fin n1 → E' l => ∀ i, e1 i ∈ A),
              ∑ e2 ∈ Finset.univ.filter (fun e2 : Fin n2 → E' l => ∀ j, e2 j ∈ B),
                B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n1 * (hi - lo) ^ n2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun e1 _ => ?_
              by_cases he1 : ∀ i, e1 i ∈ A
              · rw [ite_eq_left he1, Finset.sum_filter]
                exact Finset.sum_congr rfl fun e2 _ => by simp [he1]
              · rw [ite_eq_right he1]; simp [he1]
          _ = _ := by
              simp only [Finset.sum_const, nsmul_eq_mul, hcardA, hcardB]; push_cast; ring
      calc ((|a| / 2) ^ n1 / (n1.factorial : ℝ)) * ((|a| / 2) ^ n2 / (n2.factorial : ℝ)) * |∑ e1, ∑ e2, _|
          ≤ ((|a| / 2) ^ n1 / (n1.factorial : ℝ)) * ((|a| / 2) ^ n2 / (n2.factorial : ℝ)) *
              ((A.card : ℝ) ^ n1 * (B.card : ℝ) ^ n2 * (B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n1 * (hi - lo) ^ n2)) :=
            mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = B₀ * ((|a| / 2 * C * (A.card : ℝ) * (hi - lo)) ^ n1 / (n1.factorial : ℝ)) *
              ((|a| / 2 * C * (B.card : ℝ) * (hi - lo)) ^ n2 / (n2.factorial : ℝ)) := by
            simp only [mul_pow]; ring
  have hlhs : poisEW (A ∪ B) lo hi a G = ∑' n : ℕ, ∑ n1 ∈ Finset.range (n + 1), f n1 (n - n1) := by
    dsimp [poisEW]; refine tsum_congr fun n => ?_
    have hpart (e : Fin n → E' l) :
        (if ∀ i, e i ∈ A ∪ B then ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0) =
        ∑ S : Finset (Fin n),
          if (∀ i ∈ S, e i ∈ A) ∧ (∀ i ∉ S, e i ∈ B) then
            ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0 := by
      by_cases he : ∀ i, e i ∈ A ∪ B
      · rw [ite_eq_left he]
        let S0 := Finset.univ.filter fun i : Fin n => e i ∈ A
        rw [Finset.sum_eq_single S0]
        · have hc : (∀ i ∈ S0, e i ∈ A) ∧ (∀ i ∉ S0, e i ∈ B) :=
            ⟨fun i hi => (Finset.mem_filter.mp hi).2, fun i hi => by
              have hna : e i ∉ A := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact (Finset.mem_union.mp (he i)).resolve_left hna⟩
          rw [ite_eq_left hc]
        · intro S _ hne
          refine ite_eq_right fun ⟨h1, h2⟩ => hne (Finset.ext fun i => ?_)
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hi => h1 i hi, fun hi => by
            by_contra hns; exact Finset.disjoint_left.mp hAB hi (h2 i hns)⟩
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right he]
        symm; refine Finset.sum_eq_zero fun S _ => ite_eq_right fun ⟨h1, h2⟩ => he fun i => ?_
        by_cases hi : i ∈ S
        · exact Finset.mem_union_left B (h1 i hi)
        · exact Finset.mem_union_right A (h2 i hi)
    simp_rw [hpart]; rw [Finset.sum_comm]
    have hbyS (S : Finset (Fin n)) :
        ∑ e : Fin n → E' l, (if (∀ i ∈ S, e i ∈ A) ∧ (∀ i ∉ S, e i ∈ B) then
          ∫ t in Set.Icc (fun _ : Fin n => lo) (fun _ => hi), G (clock' e t) else 0) =
        ∑ e1 : Fin S.card → E' l, ∑ e2 : Fin (n - S.card) → E' l,
          if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
            ∫ t1 in Set.Icc (fun _ : Fin S.card => lo) (fun _ => hi),
              ∫ t2 in Set.Icc (fun _ : Fin (n - S.card) => lo) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 := by
      have hSc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      let eS := splitFinEquiv S rfl hSc
      have heS_inl_mem (i : Fin S.card) : eS.symm (Sum.inl i) ∈ S := by
        have h := eS.apply_symm_apply (Sum.inl i)
        by_contra hns
        have h1 : (Equiv.sumCompl (· ∈ S)) (Sum.inr ⟨eS.symm (Sum.inl i), hns⟩) = eS.symm (Sum.inl i) := rfl
        have h2 : eS (eS.symm (Sum.inl i)) =
            Sum.inr ((Fintype.equivFinOfCardEq (show Fintype.card {a : Fin n // a ∉ S} = n - S.card by
                rw [card_subtype_not_mem, ← hSc, Finset.card_compl, Fintype.card_fin]))
              ⟨eS.symm (Sum.inl i), hns⟩) := by
          change (eS ((Equiv.sumCompl (· ∈ S)) (Sum.inr ⟨eS.symm (Sum.inl i), hns⟩))) = _
          simp only [eS, splitFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
        rw [h2] at h; cases h
      have heS_inr_nmem (j : Fin (n - S.card)) : eS.symm (Sum.inr j) ∉ S := by
        have h := eS.apply_symm_apply (Sum.inr j)
        intro hs
        have h2 : eS (eS.symm (Sum.inr j)) =
            Sum.inl ((Fintype.equivFinOfCardEq (show Fintype.card {a : Fin n // a ∈ S} = S.card by
                rw [Fintype.card_coe]))
              ⟨eS.symm (Sum.inr j), hs⟩) := by
          change (eS ((Equiv.sumCompl (· ∈ S)) (Sum.inl ⟨eS.symm (Sum.inr j), hs⟩))) = _
          simp only [eS, splitFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
        rw [h2] at h; cases h
      have heS_mem_inl (k : Fin n) (hk : k ∈ S) : ∃ i, eS k = Sum.inl i := by
        refine ⟨(Fintype.equivFinOfCardEq (show Fintype.card {a : Fin n // a ∈ S} = S.card by
          rw [Fintype.card_coe])) ⟨k, hk⟩, ?_⟩
        change (eS ((Equiv.sumCompl (· ∈ S)) (Sum.inl ⟨k, hk⟩))) = _
        simp only [eS, splitFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
      have heS_nmem_inr (k : Fin n) (hk : k ∉ S) : ∃ j, eS k = Sum.inr j := by
        refine ⟨(Fintype.equivFinOfCardEq (show Fintype.card {a : Fin n // a ∉ S} = n - S.card by
          rw [card_subtype_not_mem, ← hSc, Finset.card_compl, Fintype.card_fin])) ⟨k, hk⟩, ?_⟩
        change (eS ((Equiv.sumCompl (· ∈ S)) (Sum.inr ⟨k, hk⟩))) = _
        simp only [eS, splitFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
      let eF : (Fin n → E' l) ≃ (Fin S.card → E' l) × (Fin (n - S.card) → E' l) :=
        { toFun := fun e => (fun i => e (eS.symm (Sum.inl i)), fun j => e (eS.symm (Sum.inr j)))
          invFun := fun p k => match eS k with | Sum.inl i => p.1 i | Sum.inr j => p.2 j
          left_inv := fun e => funext fun k => by
            dsimp only
            cases hek : eS k with
            | inl i =>
              have := congrArg eS.symm hek; rw [Equiv.symm_apply_apply] at this; exact congrArg e this.symm
            | inr j =>
              have := congrArg eS.symm hek; rw [Equiv.symm_apply_apply] at this; exact congrArg e this.symm
          right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun i => by simp) (funext fun j => by simp) }
      rw [← eF.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
      have hcond : ((∀ i ∈ S, eF.symm (e1, e2) i ∈ A) ∧ (∀ i ∉ S, eF.symm (e1, e2) i ∈ B)) ↔
          (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) := by
        constructor
        · rintro ⟨ha1, hb1⟩
          exact ⟨fun i => by simpa [eF] using ha1 _ (heS_inl_mem i),
                 fun j => by simpa [eF] using hb1 _ (heS_inr_nmem j)⟩
        · rintro ⟨ha1, hb1⟩
          exact ⟨fun k hk => by obtain ⟨i, hi⟩ := heS_mem_inl k hk; dsimp [eF]; rw [hi]; exact ha1 i,
                 fun k hk => by obtain ⟨j, hj⟩ := heS_nmem_inr k hk; dsimp [eF]; rw [hj]; exact hb1 j⟩
      by_cases hc : (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B)
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
        have hpre : (splitTimeEquiv eS) ⁻¹'
            (Set.Icc (fun _ : Fin S.card => lo) (fun _ => hi) ×ˢ
             Set.Icc (fun _ : Fin (n - S.card) => lo) (fun _ => hi)) =
            Set.Icc (fun _ : Fin n => lo) (fun _ => hi) := by
          ext t; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def]
          have ht1 (i : Fin S.card) : (splitTimeEquiv eS t).1 i = t (eS.symm (Sum.inl i)) := by
            change Equiv.piCongrLeft (fun _ => ℝ) eS t (Sum.inl i) = _
            rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
          have ht2 (j : Fin (n - S.card)) : (splitTimeEquiv eS t).2 j = t (eS.symm (Sum.inr j)) := by
            change Equiv.piCongrLeft (fun _ => ℝ) eS t (Sum.inr j) = _
            rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
          simp_rw [ht1, ht2]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
            exact ⟨fun k => by cases hs : eS k with
                    | inl i => simpa [show eS.symm (Sum.inl i) = k by rw [← hs, Equiv.symm_apply_apply]] using h1 i
                    | inr j => simpa [show eS.symm (Sum.inr j) = k by rw [← hs, Equiv.symm_apply_apply]] using h3 j,
                   fun k => by cases hs : eS k with
                    | inl i => simpa [show eS.symm (Sum.inl i) = k by rw [← hs, Equiv.symm_apply_apply]] using h2 i
                    | inr j => simpa [show eS.symm (Sum.inr j) = k by rw [← hs, Equiv.symm_apply_apply]] using h4 j⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨fun i => h1 _, fun i => h2 _⟩, ⟨fun j => h1 _, fun j => h2 _⟩⟩
        have hsp := split_integral_box eS (eF.symm (e1, e2)) hlo hlo hG
        rw [hpre] at hsp
        refine hsp.trans ?_
        have hfe1 : (fun i => eF.symm (e1, e2) (eS.symm (Sum.inl i))) = e1 :=
          funext fun i => by simp [eF]
        have hfe2 : (fun j => eF.symm (e1, e2) (eS.symm (Sum.inr j))) = e2 :=
          funext fun j => by simp [eF]
        simp_rw [hfe1, hfe2]
      · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]
    simp_rw [hbyS]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)
      (t := Finset.range (n + 1)) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n1 hn1 => ?_
    have hn1_le : n1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
    have hcard_fib : (Finset.univ.filter fun S : Finset (Fin n) => S.card = n1).card = n.choose n1 := by
      have : (Finset.univ.filter fun S : Finset (Fin n) => S.card = n1) =
          (Finset.univ : Finset (Fin n)).powersetCard n1 := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hfib_eq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = n1),
        (∑ e1 : Fin S.card → E' l, ∑ e2 : Fin (n - S.card) → E' l,
          if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
            ∫ t1 in Set.Icc (fun _ : Fin S.card => lo) (fun _ => hi),
              ∫ t2 in Set.Icc (fun _ : Fin (n - S.card) => lo) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0) =
      (n.choose n1 : ℝ) * ∑ e1 : Fin n1 → E' l, ∑ e2 : Fin (n - n1) → E' l,
          if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
            ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
              ∫ t2 in Set.Icc (fun _ : Fin (n - n1) => lo) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 := by
      let term (m : ℕ) : ℝ :=
        ∑ e1 : Fin m → E' l, ∑ e2 : Fin (n - m) → E' l,
          if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
            ∫ t1 in Set.Icc (fun _ : Fin m => lo) (fun _ => hi),
              ∫ t2 in Set.Icc (fun _ : Fin (n - m) => lo) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0
      calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = n1), term S.card
          = ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = n1), term n1 :=
            Finset.sum_congr rfl fun S hS => congrArg term (Finset.mem_filter.mp hS).2
        _ = (n.choose n1 : ℝ) * term n1 := by rw [Finset.sum_const, nsmul_eq_mul, hcard_fib]
    rw [hfib_eq]; dsimp [f]
    have hch : (a / 2) ^ n / (n.factorial : ℝ) * (n.choose n1 : ℝ) =
        ((a / 2) ^ n1 / (n1.factorial : ℝ)) * ((a / 2) ^ (n - n1) / ((n - n1).factorial : ℝ)) := by
      have hbin := Nat.choose_mul_factorial_mul_factorial hn1_le
      have hbinR : (n.choose n1 : ℝ) * (n1.factorial : ℝ) * ((n - n1).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast hbin
      have hp : (a / 2) ^ n = (a / 2) ^ n1 * (a / 2) ^ (n - n1) := by
        rw [← pow_add, Nat.add_sub_cancel' hn1_le]
      have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hf1 : (n1.factorial : ℝ) ≠ 0 := by positivity
      have hf2 : ((n - n1).factorial : ℝ) ≠ 0 := by positivity
      rw [hp]; field_simp [hf0, hf1, hf2]
      linear_combination ((a / 2) ^ n1 * (a / 2) ^ (n - n1)) * hbinR
    rw [← mul_assoc, hch]
  have hrhs : poisEW A lo hi a (fun w1 => poisEW B lo hi a (fun w2 => G (mergeW w1 w2))) =
      ∑' n1 : ℕ, ∑' n2 : ℕ, f n1 n2 := by
    dsimp [poisEW]; refine tsum_congr fun n1 => ?_
    have hpull (e1 : Fin n1 → E' l) (he1 : ∀ i, e1 i ∈ A) :
        ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
          (∑' n2 : ℕ, (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
            if ∀ j, e2 j ∈ B then ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0) =
        ∑' n2 : ℕ, (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
          if ∀ j, e2 j ∈ B then ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 := by
      obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
      have hterm_int (n2 : ℕ) : IntegrableOn (fun t1 : Fin n1 → ℝ =>
          (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
            if ∀ j, e2 j ∈ B then ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0)
          (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)) := by
        refine Integrable.const_mul (int_fsum _ _ fun e2 _ => ?_) _
        by_cases he2 : ∀ j, e2 j ∈ B
        · simp_rw [ite_eq_left he2]
          have hfin1 : (volume : Measure (Fin n1 → ℝ)) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)) ≠ ⊤ := by
            rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
          have hjm : Measurable (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) =>
              G (mergeW (clock' e1 p.1) (clock' e2 p.2))) := by
            have : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => G (mergeW (clock' e1 p.1) (clock' e2 p.2))) =
                fun p => G (clock' (Fin.append e1 e2) (Fin.append p.1 p.2)) :=
              funext fun p => by rw [clock'_append]
            rw [this]
            exact (hmeas _ _).comp (continuous_pi fun i => by
              induction i using Fin.addCases with
              | left j =>
                have hf : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.castAdd n2 j)) =
                    fun p => p.1 j := funext fun p => Fin.append_left p.1 p.2 j
                rw [hf]; exact (continuous_apply j).comp continuous_fst
              | right j =>
                have hf : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.natAdd n1 j)) =
                    fun p => p.2 j := funext fun p => Fin.append_right p.1 p.2 j
                rw [hf]; exact (continuous_apply j).comp continuous_snd).measurable
          refine (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2) hfin1).mono'
            hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
            (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n1)) fun t1 ht1 => ?_))
          have hinj1 : Function.Injective t1 := fun i j h => by by_contra hij; exact ht1 ⟨i, j, hij, h⟩
          have h1 := MeasureTheory.norm_integral_le_integral_norm
            (f := fun t2 : Fin n2 → ℝ => G (mergeW (clock' e1 t1) (clock' e2 t2)))
            (μ := volume.restrict (Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi)))
          have hfin2 : (volume : Measure (Fin n2 → ℝ)) (Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi)) ≠ ⊤ := by
            rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
          have hG2 : PoisBd (fun w2 => G (mergeW (clock' e1 t1) w2)) :=
            ⟨⟨B₀ * C ^ n1, C, by positivity, hC, fun w2 => by
              refine (hbd _).trans ?_
              have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
              rw [mul_assoc, ← pow_add]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) w2; omega)) hB₀⟩,
             fun m e2' => by
               have : (fun t2 => G (mergeW (clock' e1 t1) (clock' e2' t2))) =
                   fun t2 => G (clock' (Fin.append e1 e2') (Fin.append t1 t2)) :=
                 funext fun t2 => by rw [clock'_append]
               rw [this]
               exact (hmeas _ _).comp (continuous_pi fun i => by
                 induction i using Fin.addCases with
                 | left _ => simpa only [Fin.append_left] using continuous_const
                 | right j => simpa only [Fin.append_right] using continuous_apply j).measurable⟩
          have h2 := MeasureTheory.integral_mono_ae (integrable_pois_term (A := B) hlo hG2 (e := e2)).norm
            (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2) hfin2)
            (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n2)) fun t2 ht2 => by
              have hinj2 : Function.Injective t2 := fun i j h => by by_contra hij; exact ht2 ⟨i, j, hij, h⟩
              have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
              have htc2 : tickCount Finset.univ (clock' e2 t2) = n2 := by
                rw [tickCount_clock_of_inj Finset.univ e2 t2 hinj2]; simp
              change ‖G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ _
              rw [Real.norm_eq_abs]; refine (hbd _).trans ?_
              rw [mul_assoc, ← pow_add]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) (clock' e2 t2); omega)) hB₀))
          exact (h1.trans h2).trans_eq (by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
              vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity)]; ring)
        · simp_rw [ite_eq_right he2]; exact integrableOn_zero
      have hsum_int : Summable fun n2 : ℕ => ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
          ‖(a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
            if ∀ j, e2 j ∈ B then ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0‖ := by
        refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
          (fun n2 => ?_)
          (by
            simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (|a| / 2 * C * (B.card : ℝ) * (hi - lo))).mul_left
              (B₀ * C ^ n1 * (hi - lo) ^ n1))
        have hfin1 : (volume : Measure (Fin n1 → ℝ)) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)) ≠ ⊤ := by
          rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
        have hle := MeasureTheory.integral_mono_ae (hterm_int n2).norm
          (integrableOn_const (C := B₀ * C ^ n1 * (|a| / 2 * C * (B.card : ℝ) * (hi - lo)) ^ n2 / (n2.factorial : ℝ)) hfin1)
          (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n1)) fun t1 ht1 => by
            have hinj1 : Function.Injective t1 := fun i j h => by by_contra hij; exact ht1 ⟨i, j, hij, h⟩
            have hG2 := poisEW_term_norm_le (n := n2) (A := B) (a := a) hlo (B₀ := B₀ * C ^ n1) (C := C) (by positivity) hC
              (G := fun w2 => G (mergeW (clock' e1 t1) w2))
              (fun w2 => by
                refine (hbd _).trans ?_
                have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                  rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
                rw [mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) w2; omega)) hB₀)
              (fun m e2' => by
                have : (fun t2 => G (mergeW (clock' e1 t1) (clock' e2' t2))) =
                    fun t2 => G (clock' (Fin.append e1 e2') (Fin.append t1 t2)) :=
                  funext fun t2 => by rw [clock'_append]
                rw [this]
                exact (hmeas _ _).comp (continuous_pi fun i => by
                  induction i using Fin.addCases with
                  | left _ => simpa only [Fin.append_left] using continuous_const
                  | right j => simpa only [Fin.append_right] using continuous_apply j).measurable)
            change ‖(a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
              if ∀ j, e2 j ∈ B then ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0‖ ≤ _
            rw [Real.norm_eq_abs]
            convert hG2 using 1))
        exact hle.trans_eq (by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity)]; ring)
      rw [MeasureTheory.integral_tsum (fun n2 => (hterm_int n2).aestronglyMeasurable) (by
        have hconv : (fun n2 => ∫⁻ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
            ‖(a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
              if ∀ j, e2 j ∈ B then ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0‖ₑ) =
            fun n2 => ENNReal.ofReal (∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
              ‖(a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
                if ∀ j, e2 j ∈ B then ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                  G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0‖) :=
          funext fun n2 => (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hterm_int n2)).symm
        rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _) hsum_int]
        exact ENNReal.ofReal_ne_top)]
      refine tsum_congr fun n2 => ?_
      rw [MeasureTheory.integral_const_mul]; congr 1
      rw [integral_fsum _ _ fun e2 _ => by
        by_cases he2 : ∀ j, e2 j ∈ B
        · simp_rw [ite_eq_left he2]
          have hfin1 : (volume : Measure (Fin n1 → ℝ)) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)) ≠ ⊤ := by
            rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
          have hjm : Measurable (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) =>
              G (mergeW (clock' e1 p.1) (clock' e2 p.2))) := by
            have : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => G (mergeW (clock' e1 p.1) (clock' e2 p.2))) =
                fun p => G (clock' (Fin.append e1 e2) (Fin.append p.1 p.2)) :=
              funext fun p => by rw [clock'_append]
            rw [this]
            exact (hmeas _ _).comp (continuous_pi fun i => by
              induction i using Fin.addCases with
              | left j =>
                have hf : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.castAdd n2 j)) =
                    fun p => p.1 j := funext fun p => Fin.append_left p.1 p.2 j
                rw [hf]; exact (continuous_apply j).comp continuous_fst
              | right j =>
                have hf : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.natAdd n1 j)) =
                    fun p => p.2 j := funext fun p => Fin.append_right p.1 p.2 j
                rw [hf]; exact (continuous_apply j).comp continuous_snd).measurable
          refine (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2) hfin1).mono'
            hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
            (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n1)) fun t1 ht1 => by
              have hinj1 : Function.Injective t1 := fun i j h => by by_contra hij; exact ht1 ⟨i, j, hij, h⟩
              have h1 := MeasureTheory.norm_integral_le_integral_norm
                (f := fun t2 : Fin n2 → ℝ => G (mergeW (clock' e1 t1) (clock' e2 t2)))
                (μ := volume.restrict (Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi)))
              have hfin2 : (volume : Measure (Fin n2 → ℝ)) (Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi)) ≠ ⊤ := by
                rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
              have hG2 : PoisBd (fun w2 => G (mergeW (clock' e1 t1) w2)) :=
                ⟨⟨B₀ * C ^ n1, C, by positivity, hC, fun w2 => by
                  refine (hbd _).trans ?_
                  have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                    rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
                  rw [mul_assoc, ← pow_add]
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) w2; omega)) hB₀⟩,
                 fun m e2' => by
                   have : (fun t2 => G (mergeW (clock' e1 t1) (clock' e2' t2))) =
                       fun t2 => G (clock' (Fin.append e1 e2') (Fin.append t1 t2)) :=
                     funext fun t2 => by rw [clock'_append]
                   rw [this]
                   exact (hmeas _ _).comp (continuous_pi fun i => by
                     induction i using Fin.addCases with
                     | left _ => simpa only [Fin.append_left] using continuous_const
                     | right j => simpa only [Fin.append_right] using continuous_apply j).measurable⟩
              have h2 := MeasureTheory.integral_mono_ae (integrable_pois_term (A := B) hlo hG2 (e := e2)).norm
                (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2) hfin2)
                (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n2)) fun t2 ht2 => by
                  have hinj2 : Function.Injective t2 := fun i j h => by by_contra hij; exact ht2 ⟨i, j, hij, h⟩
                  have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                    rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
                  have htc2 : tickCount Finset.univ (clock' e2 t2) = n2 := by
                    rw [tickCount_clock_of_inj Finset.univ e2 t2 hinj2]; simp
                  change ‖G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ _
                  rw [Real.norm_eq_abs]; refine (hbd _).trans ?_
                  rw [mul_assoc, ← pow_add]
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) (clock' e2 t2); omega)) hB₀))
              exact (h1.trans h2).trans_eq (by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                  vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity)]; ring)))
        · simp_rw [ite_eq_right he2]; exact integrableOn_zero]
      refine Finset.sum_congr rfl fun e2 _ => ?_
      split_ifs <;> simp
    have hstep1 : (∑ e1 : Fin n1 → E' l, if ∀ i, e1 i ∈ A then
        ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
          poisEW B lo hi a (fun w2 => G (mergeW (clock' e1 t1) w2)) else 0) =
      ∑' n2 : ℕ, (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
        if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
          ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 := by
      have hs_e1 (e1 : Fin n1 → E' l) : Summable fun n2 : ℕ =>
          if ∀ i, e1 i ∈ A then (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
            if ∀ j, e2 j ∈ B then ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
              ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 else 0 := by
        by_cases he1 : ∀ i, e1 i ∈ A
        · simp_rw [ite_eq_left he1]
          obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hG
          refine Summable.of_norm_bounded
            (g := fun n2 : ℕ => B₀ * C ^ n1 * (hi - lo) ^ n1 *
              ((|a| / 2 * C * (B.card : ℝ) * (hi - lo)) ^ n2 / (n2.factorial : ℝ)))
            (by simpa [mul_div_assoc] using (Real.summable_pow_div_factorial
              (|a| / 2 * C * (B.card : ℝ) * (hi - lo))).mul_left (B₀ * C ^ n1 * (hi - lo) ^ n1))
            fun n2 => ?_
          rw [norm_mul, norm_div, norm_pow]
          simp only [Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num, Nat.abs_cast]
          have hcardB : (Finset.univ.filter fun e2 : Fin n2 → E' l => ∀ j, e2 j ∈ B).card = B.card ^ n2 := by
            let e' : {e : Fin n2 → E' l // ∀ j, e j ∈ B} ≃ (Fin n2 → {x : E' l // x ∈ B}) :=
              { toFun := fun f i => ⟨f.val i, f.property i⟩, invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
          have hsum_bd : |∑ e2 : Fin n2 → E' l, if ∀ j, e2 j ∈ B then
              ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
                ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                  G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0| ≤
              (B.card : ℝ) ^ n2 * (B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n1 * (hi - lo) ^ n2) := by
            calc _ ≤ ∑ e2 : Fin n2 → E' l, if ∀ j, e2 j ∈ B then
                    B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n1 * (hi - lo) ^ n2 else 0 := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e2 _ => ?_)
                  by_cases he2 : ∀ j, e2 j ∈ B
                  · rw [ite_eq_left he2, ite_eq_left he2]
                    have hfin1 : (volume : Measure (Fin n1 → ℝ)) (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)) ≠ ⊤ := by
                      rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
                    have hjm : Measurable (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) =>
                        G (mergeW (clock' e1 p.1) (clock' e2 p.2))) := by
                      have : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => G (mergeW (clock' e1 p.1) (clock' e2 p.2))) =
                          fun p => G (clock' (Fin.append e1 e2) (Fin.append p.1 p.2)) :=
                        funext fun p => by rw [clock'_append]
                      rw [this]
                      exact (hmeas _ _).comp (continuous_pi fun i => by
                        induction i using Fin.addCases with
                        | left j =>
                          have hfun : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.castAdd n2 j)) =
                              fun p => p.1 j := funext fun p => Fin.append_left p.1 p.2 j
                          rw [hfun]; exact (continuous_apply j).comp continuous_fst
                        | right j =>
                          have hfun : (fun p : (Fin n1 → ℝ) × (Fin n2 → ℝ) => Fin.append p.1 p.2 (Fin.natAdd n1 j)) =
                              fun p => p.2 j := funext fun p => Fin.append_right p.1 p.2 j
                          rw [hfun]; exact (continuous_apply j).comp continuous_snd).measurable
                    have hae1 : ∀ᵐ t1 ∂volume.restrict (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)),
                        ‖∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                          G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2 :=
                      ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n1)) fun t1 ht1 => by
                        have hinj1 : Function.Injective t1 := fun i j h => by by_contra hij; exact ht1 ⟨i, j, hij, h⟩
                        have hfin2 : (volume : Measure (Fin n2 → ℝ)) (Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi)) ≠ ⊤ := by
                          rw [vol_Icc_const hlo]; exact ENNReal.ofReal_ne_top
                        have hG2 : PoisBd (fun w2 => G (mergeW (clock' e1 t1) w2)) :=
                          ⟨⟨B₀ * C ^ n1, C, by positivity, hC, fun w2 => by
                            refine (hbd _).trans ?_
                            have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                              rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
                            rw [mul_assoc, ← pow_add]
                            exact mul_le_mul_of_nonneg_left
                              (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) w2; omega)) hB₀⟩,
                           fun m e2' => by
                             have : (fun t2 => G (mergeW (clock' e1 t1) (clock' e2' t2))) =
                                 fun t2 => G (clock' (Fin.append e1 e2') (Fin.append t1 t2)) :=
                               funext fun t2 => by rw [clock'_append]
                             rw [this]
                             exact (hmeas _ _).comp (continuous_pi fun i => Fin.addCases
                               (fun _ => by simpa only [Fin.append_left] using continuous_const)
                               (fun j => by simpa only [Fin.append_right] using continuous_apply j) i).measurable⟩
                        exact (MeasureTheory.norm_integral_le_integral_norm _).trans
                          ((MeasureTheory.integral_mono_ae (integrable_pois_term (A := B) hlo hG2 (e := e2)).norm
                            (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2) hfin2)
                            (ae_restrict_of_ae (Filter.eventually_of_mem (compl_mem_ae_iff.mpr (vol_bad_times_general n2)) fun t2 ht2 => by
                              have hinj2 : Function.Injective t2 := fun i j h => by by_contra hij; exact ht2 ⟨i, j, hij, h⟩
                              have htc1 : tickCount Finset.univ (clock' e1 t1) = n1 := by
                                rw [tickCount_clock_of_inj Finset.univ e1 t1 hinj1]; simp
                              have htc2 : tickCount Finset.univ (clock' e2 t2) = n2 := by
                                rw [tickCount_clock_of_inj Finset.univ e2 t2 hinj2]; simp
                              change ‖G (mergeW (clock' e1 t1) (clock' e2 t2))‖ ≤ _
                              rw [Real.norm_eq_abs]; refine (hbd _).trans ?_
                              rw [mul_assoc, ← pow_add]
                              exact mul_le_mul_of_nonneg_left
                                (pow_le_pow_right₀ hC (by have := tickCount_mergeW_le Finset.univ (clock' e1 t1) (clock' e2 t2); omega)) hB₀))).trans_eq (by
                            rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                              vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity)]; ring)))
                    have h1 := MeasureTheory.norm_integral_le_integral_norm
                      (f := fun t1 => ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                        G (mergeW (clock' e1 t1) (clock' e2 t2)))
                      (μ := volume.restrict (Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi)))
                    rw [Real.norm_eq_abs] at h1
                    have hint1 := (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2) hfin1).mono'
                      hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable hae1
                    exact (h1.trans (MeasureTheory.integral_mono_ae hint1.norm
                      (integrableOn_const (C := B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n2) hfin1)
                      (hae1.mono fun _ ht => by dsimp only; exact ht))).trans_eq (by
                        rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                          vol_Icc_const hlo, ENNReal.toReal_ofReal (by positivity)]; ring)
                  · rw [ite_eq_right he2, ite_eq_right he2, abs_zero]
              _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcardB]; push_cast; rfl
          calc ((|a| / 2) ^ n2 / (n2.factorial : ℝ)) * |∑ e2, _|
              ≤ ((|a| / 2) ^ n2 / (n2.factorial : ℝ)) *
                  ((B.card : ℝ) ^ n2 * (B₀ * C ^ n1 * C ^ n2 * (hi - lo) ^ n1 * (hi - lo) ^ n2)) :=
                mul_le_mul_of_nonneg_left hsum_bd (by positivity)
            _ = _ := by simp only [mul_pow]; ring
        · simp_rw [ite_eq_right he1]; exact summable_zero
      calc _ = ∑ e1 : Fin n1 → E' l, ∑' n2 : ℕ,
              if ∀ i, e1 i ∈ A then (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e2 : Fin n2 → E' l,
                if ∀ j, e2 j ∈ B then ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
                  ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
                    G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 else 0 :=
            Finset.sum_congr rfl fun e1 _ => by
              by_cases he1 : ∀ i, e1 i ∈ A
              · simp_rw [ite_eq_left he1]; exact hpull e1 he1
              · simp [he1]
        _ = ∑' n2 : ℕ, ∑ e1 : Fin n1 → E' l, _ := (Summable.tsum_finsetSum fun e1 _ => hs_e1 e1).symm
        _ = _ := tsum_congr fun n2 => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e1 _ => ?_
            by_cases he1 : ∀ i, e1 i ∈ A
            · simp [he1]
            · simp [he1]
    have hstep1' : (∑ e1 : Fin n1 → E' l, if ∀ i, e1 i ∈ A then
        ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
          poisEW B lo hi a (fun w2 => G (mergeW (clock' e1 t1) w2)) else 0) =
      ∑' n2 : ℕ, (a / 2) ^ n2 / (n2.factorial : ℝ) * ∑ e1 : Fin n1 → E' l, ∑ e2 : Fin n2 → E' l,
        if (∀ i, e1 i ∈ A) ∧ (∀ j, e2 j ∈ B) then
          ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
            ∫ t2 in Set.Icc (fun _ : Fin n2 => lo) (fun _ => hi),
              G (mergeW (clock' e1 t1) (clock' e2 t2)) else 0 := hstep1
    change (a / 2) ^ n1 / (n1.factorial : ℝ) *
      (∑ e1 : Fin n1 → E' l, if ∀ i, e1 i ∈ A then
        ∫ t1 in Set.Icc (fun _ : Fin n1 => lo) (fun _ => hi),
          poisEW B lo hi a (fun w2 => G (mergeW (clock' e1 t1) w2)) else 0) = _
    rw [hstep1', ← tsum_mul_left]
    refine tsum_congr fun n2 => by dsimp [f]; ring
  rw [hlhs, hrhs, tsum_antidiag_eq_tsum_prod f hf_sum]

end FCCC.CB4
end
