import Mathlib

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel

/-!
Core definitions for the finite torus interchange process on `(ZMod (l + 3))^d`,
matching the frozen statement of `TothArcDiscrepancyRate` definitionally, together with
the finite discrete-time `N`-slice Bernoulli(`β / N`) switch network approximation and
its `N → ∞` Poisson limit `tendsto_discAvg_avg`.
-/

abbrev X (d l : ℕ) : Type := Fin d → ZMod (l + 3)

abbrev E (d l : ℕ) : Type := X d l × Fin d

abbrev V (d l : ℕ) : ℕ := (l + 3) ^ d

def step (d l : ℕ) (e : E d l) : Equiv.Perm (X d l) :=
  Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)

def net (d l n : ℕ) (e : Fin n → E d l) : Equiv.Perm (X d l) :=
  ((List.finRange n).map (fun i => step d l (e i))).prod

noncomputable def avg (d l : ℕ) (t : ℝ) (f : Equiv.Perm (X d l) → ℝ) : ℝ :=
  Real.exp (-(d : ℝ) * V d l * t) * ∑' n : ℕ,
    t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, f (net d l n e)

def len (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) : ℕ :=
  ((List.range (V d l + 1)).filter (fun j => decide
    (0 < j ∧ Nat.iterate (σ : X d l → X d l) j x = x))).headD 0

noncomputable def above (d l : ℕ) (σ : Equiv.Perm (X d l)) (j : ℕ) : ℝ :=
  ∑ x : X d l, if j ≤ len d l σ x then (1 : ℝ) / len d l σ x else 0

noncomputable def ranks (d l : ℕ) (σ : Equiv.Perm (X d l)) (i : ℕ) : ℝ :=
  ((((Finset.range (V d l + 1)).filter (fun j => (i : ℝ) < above d l σ j)).sup id : ℕ) : ℝ) /
    V d l

def box (d l : ℕ) (z : X d l) (r : ℕ) : Finset (X d l) :=
  Finset.univ.filter (fun x : X d l => ∀ i, (x i - z i).val < r)

def arc (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) (n : ℕ) : Finset (X d l) :=
  (Finset.range n).image (fun k => Nat.iterate (σ : X d l → X d l) k x)

noncomputable def arcDiscrep (d l r : ℕ) (z : X d l) (σ : Equiv.Perm (X d l)) : ℝ :=
  sSup {t : ℝ | ∃ x : X d l, ∃ n : ℕ, n ≤ len d l σ x ∧
    t = |(((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) - (n : ℝ) / V d l|}

/-! ### Basic cardinalities and cycle / box / arc properties -/

theorem card_X (d l : ℕ) : Fintype.card (X d l) = V d l := by
  simp [X, V, ZMod.card]

theorem card_E (d l : ℕ) : Fintype.card (E d l) = d * V d l := by
  simp [E, mul_comm]

theorem V_pos (d l : ℕ) : 0 < V d l := by
  unfold V
  exact pow_pos (by omega) d

theorem len_spec (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    0 < len d l σ x ∧ len d l σ x ≤ V d l ∧
    Nat.iterate (σ : X d l → X d l) (len d l σ x) x = x ∧
    ∀ k : ℕ, 0 < k → k < len d l σ x → Nat.iterate (σ : X d l → X d l) k x ≠ x := by
  classical
  have hper : ∃ j : ℕ, 0 < j ∧ j ≤ V d l ∧ Nat.iterate (σ : X d l → X d l) j x = x := by
    have hcard : Fintype.card (X d l) < Fintype.card (Fin (V d l + 1)) := by
      rw [card_X, Fintype.card_fin]
      omega
    obtain ⟨a, b, hab, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (V d l + 1) => Nat.iterate (σ : X d l → X d l) k.val x) hcard
    have hord : a.val < b.val ∨ b.val < a.val := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact Or.inl h
      · exact Or.inr h
    suffices ∀ u v : Fin (V d l + 1), u.val < v.val →
        Nat.iterate (σ : X d l → X d l) u.val x = Nat.iterate (σ : X d l → X d l) v.val x →
        ∃ j : ℕ, 0 < j ∧ j ≤ V d l ∧ Nat.iterate (σ : X d l → X d l) j x = x by
      rcases hord with h | h
      · exact this a b h heq
      · exact this b a h heq.symm
    intro u v huv huv_eq
    refine ⟨v.val - u.val, by omega, by omega, ?_⟩
    have hdecomp : v.val = u.val + (v.val - u.val) := by omega
    rw [hdecomp, Function.iterate_add_apply] at huv_eq
    have hinj : Function.Injective (Nat.iterate (σ : X d l → X d l) u.val) :=
      σ.injective.iterate u.val
    exact (hinj huv_eq).symm
  let P : ℕ → Bool := fun j => decide (0 < j ∧ Nat.iterate (σ : X d l → X d l) j x = x)
  let L := (List.range (V d l + 1)).filter P
  have hne : L ≠ [] := by
    obtain ⟨j, hjpos, hjle, hjeq⟩ := hper
    intro hemp
    have hmem : j ∈ L := by
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hjpos, hjeq⟩⟩
    rw [hemp] at hmem
    simp at hmem
  cases hL : L with
  | nil => exact absurd hL hne
  | cons m rest =>
    have hlen : len d l σ x = m := by
      change L.headD 0 = m
      rw [hL]
      rfl
    have hm_mem : m ∈ L := by rw [hL]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range] at hm_mem
    have hmP : 0 < m ∧ Nat.iterate (σ : X d l → X d l) m x = x :=
      of_decide_eq_true hm_mem.2
    rw [hlen]
    refine ⟨hmP.1, by omega, hmP.2, ?_⟩
    intro k hkpos hklt hkeq
    have hk_mem : k ∈ L := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, decide_eq_true ⟨hkpos, hkeq⟩⟩
    have hsorted : L.Pairwise (· < ·) :=
      (List.pairwise_lt_range).filter P
    rw [hL] at hsorted hk_mem
    rcases List.mem_cons.mp hk_mem with rfl | hrest
    · omega
    · have hmltk : m < k := (List.pairwise_cons.mp hsorted).1 k hrest
      omega

theorem len_pos (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) : 0 < len d l σ x :=
  (len_spec d l σ x).1

theorem len_le_V (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) : len d l σ x ≤ V d l :=
  (len_spec d l σ x).2.1

theorem iterate_len_eq (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    Nat.iterate (σ : X d l → X d l) (len d l σ x) x = x :=
  (len_spec d l σ x).2.2.1

theorem card_arc (d l : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) (n : ℕ) (hn : n ≤ len d l σ x) :
    (arc d l σ x n).card = n := by
  unfold arc
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  dsimp only at hab
  by_contra hne
  have hspec := (len_spec d l σ x).2.2.2
  have haux : ∀ u v : ℕ, u < n → v < n → u < v →
      Nat.iterate (σ : X d l → X d l) u x = Nat.iterate (σ : X d l → X d l) v x → False := by
    intro u v hu hv huv heq
    have hdecomp : v = u + (v - u) := by omega
    rw [hdecomp, Function.iterate_add_apply] at heq
    have hinj : Function.Injective (Nat.iterate (σ : X d l → X d l) u) := σ.injective.iterate u
    have hfix : Nat.iterate (σ : X d l → X d l) (v - u) x = x := (hinj heq).symm
    exact hspec (v - u) (by omega) (by omega) hfix
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact haux a b ha hb hlt hab
  · exact haux b a hb ha hlt hab.symm

theorem card_box (d l : ℕ) (z : X d l) (r : ℕ) (hr : r ≤ l + 3) :
    (box d l z r).card = r ^ d := by
  classical
  let s : Finset (ZMod (l + 3)) := Finset.univ.filter (fun a : ZMod (l + 3) => a.val < r)
  have hs : s.card = r := by
    have hbij : s = (Finset.range r).image (fun k : ℕ => (k : ZMod (l + 3))) := by
      ext a
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ha
        exact ⟨a.val, ha, ZMod.natCast_zmod_val a⟩
      · rintro ⟨k, hk, rfl⟩
        rw [ZMod.val_natCast_of_lt (by omega)]
        exact hk
    rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at hab
    have h1 : ((a : ZMod (l + 3))).val = a := ZMod.val_natCast_of_lt (by omega)
    have h2 : ((b : ZMod (l + 3))).val = b := ZMod.val_natCast_of_lt (by omega)
    rw [← h1, ← h2, hab]
  let e : X d l ≃ X d l := Equiv.addRight z
  have hbox : box d l z r = (Fintype.piFinset (fun _ : Fin d => s)).map e.toEmbedding := by
    ext x
    simp only [box, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fintype.mem_piFinset, Equiv.toEmbedding_apply, e, Equiv.coe_addRight, s]
    constructor
    · intro hx
      refine ⟨x - z, ?_, sub_add_cancel x z⟩
      intro i
      exact hx i
    · rintro ⟨y, hy, rfl⟩ i
      simpa using hy i
  rw [hbox, Finset.card_map, Fintype.card_piFinset]
  simp [hs]

theorem box_full (d l : ℕ) (z : X d l) : box d l z (l + 3) = Finset.univ := by
  ext x
  simp only [box, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro i
  exact ZMod.val_lt (x i - z i)

theorem arcDiscrep_set_nonempty (d l r : ℕ) (z : X d l) (σ : Equiv.Perm (X d l)) :
    {t : ℝ | ∃ x : X d l, ∃ n : ℕ, n ≤ len d l σ x ∧
      t = |(((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) - (n : ℝ) / V d l|}.Nonempty := by
  refine ⟨0, (fun _ => 0), 0, Nat.zero_le _, ?_⟩
  simp [arc]

theorem arcDiscrep_set_bddAbove (d l r : ℕ) (z : X d l) (σ : Equiv.Perm (X d l))
    (hr1 : 1 ≤ r) (hr2 : r ≤ l + 3) :
    ∀ t ∈ {t : ℝ | ∃ x : X d l, ∃ n : ℕ, n ≤ len d l σ x ∧
      t = |(((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) - (n : ℝ) / V d l|},
      0 ≤ t ∧ t ≤ 1 := by
  rintro t ⟨x, n, hn, rfl⟩
  refine ⟨abs_nonneg _, ?_⟩
  have hcard_le : (arc d l σ x n ∩ box d l z r).card ≤ r ^ d := by
    calc (arc d l σ x n ∩ box d l z r).card
        ≤ (box d l z r).card := Finset.card_le_card Finset.inter_subset_right
      _ = r ^ d := card_box d l z r hr2
  have h1_nn : 0 ≤ ((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d := by positivity
  have h1_le : ((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hcard_le
  have h2_nn : 0 ≤ (n : ℝ) / V d l := by positivity
  have h2_le : (n : ℝ) / V d l ≤ 1 := by
    rw [div_le_one (by exact_mod_cast V_pos d l)]
    exact_mod_cast hn.trans (len_le_V d l σ x)
  rw [abs_le]
  constructor <;> linarith

theorem arcDiscrep_nonneg (d l r : ℕ) (z : X d l) (σ : Equiv.Perm (X d l))
    (hr1 : 1 ≤ r) (hr2 : r ≤ l + 3) :
    0 ≤ arcDiscrep d l r z σ := by
  unfold arcDiscrep
  have hne := arcDiscrep_set_nonempty d l r z σ
  have hbdd : BddAbove {t : ℝ | ∃ x : X d l, ∃ n : ℕ, n ≤ len d l σ x ∧
      t = |(((arc d l σ x n ∩ box d l z r).card : ℝ) / (r : ℝ) ^ d) - (n : ℝ) / V d l|} :=
    ⟨1, fun t ht => (arcDiscrep_set_bddAbove d l r z σ hr1 hr2 t ht).2⟩
  exact le_csSup_of_le hbdd hne.some_mem (arcDiscrep_set_bddAbove d l r z σ hr1 hr2 _ hne.some_mem).1

theorem arcDiscrep_le_one (d l r : ℕ) (z : X d l) (σ : Equiv.Perm (X d l))
    (hr1 : 1 ≤ r) (hr2 : r ≤ l + 3) :
    arcDiscrep d l r z σ ≤ 1 := by
  unfold arcDiscrep
  exact csSup_le (arcDiscrep_set_nonempty d l r z σ)
    (fun t ht => (arcDiscrep_set_bddAbove d l r z σ hr1 hr2 t ht).2)

theorem arcDiscrep_eq_zero_of_full (d l : ℕ) (z : X d l) (σ : Equiv.Perm (X d l)) :
    arcDiscrep d l (l + 3) z σ = 0 := by
  unfold arcDiscrep
  have hset : {t : ℝ | ∃ x : X d l, ∃ n : ℕ, n ≤ len d l σ x ∧
      t = |(((arc d l σ x n ∩ box d l z (l + 3)).card : ℝ) / ((l + 3 : ℕ) : ℝ) ^ d) -
        (n : ℝ) / V d l|} = {0} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, n, hn, rfl⟩
      rw [box_full, Finset.inter_univ, card_arc d l σ x n hn]
      simp [V]
    · rintro rfl
      refine ⟨(fun _ => 0), 0, Nat.zero_le _, ?_⟩
      simp [arc]
  rw [hset, csSup_singleton]

/-! ### Properties of the continuous-time expectation `avg` -/

theorem summable_avg_term (d l : ℕ) (t : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, f (net d l n e)) := by
  classical
  let M : ℝ := ∑ σ : Equiv.Perm (X d l), |f σ|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hbound : ∀ n : ℕ,
      ‖t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, f (net d l n e)‖ ≤
        M * ((|t| * (d * V d l : ℝ)) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hsum : |∑ e : Fin n → E d l, f (net d l n e)| ≤ M * (d * V d l : ℝ) ^ n := by
      calc |∑ e : Fin n → E d l, f (net d l n e)|
          ≤ ∑ e : Fin n → E d l, |f (net d l n e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Fin n → E d l, M := by
            apply Finset.sum_le_sum
            intro e _
            exact Finset.single_le_sum (f := fun σ => |f σ|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ (net d l n e))
        _ = (Fintype.card (Fin n → E d l) : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = M * (d * V d l : ℝ) ^ n := by
            rw [Fintype.card_fun, Fintype.card_fin, card_E]
            push_cast
            ring
    calc |t| ^ n / (n.factorial : ℝ) * |∑ e : Fin n → E d l, f (net d l n e)|
        ≤ |t| ^ n / (n.factorial : ℝ) * (M * (d * V d l : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M * ((|t| * (d * V d l : ℝ)) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow]
          ring
  have hdom : Summable (fun n : ℕ => M * ((|t| * (d * V d l : ℝ)) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (|t| * (d * V d l : ℝ))).mul_left M
  exact Summable.of_norm_bounded hdom hbound

theorem avg_const (d l : ℕ) (t c : ℝ) :
    avg d l t (fun _ => c) = c := by
  unfold avg
  have hterm : ∀ n : ℕ,
      t ^ n / (n.factorial : ℝ) * ∑ _e : Fin n → E d l, c =
        c * (((d : ℝ) * V d l * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      card_E, nsmul_eq_mul]
    push_cast
    rw [mul_pow, mul_pow]
    ring
  simp_rw [hterm, tsum_mul_left]
  have hexp : ∑' n : ℕ, ((d : ℝ) * V d l * t) ^ n / (n.factorial : ℝ) =
      Real.exp ((d : ℝ) * V d l * t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp]
  have hcancel : Real.exp (-(d : ℝ) * V d l * t) * Real.exp ((d : ℝ) * V d l * t) = 1 := by
    rw [← Real.exp_add]
    have : -(d : ℝ) * V d l * t + (d : ℝ) * V d l * t = 0 := by ring
    rw [this, Real.exp_zero]
  calc Real.exp (-(d : ℝ) * V d l * t) * (c * Real.exp ((d : ℝ) * V d l * t))
      = c * (Real.exp (-(d : ℝ) * V d l * t) * Real.exp ((d : ℝ) * V d l * t)) := by ring
    _ = c := by rw [hcancel, mul_one]

theorem avg_mono (d l : ℕ) (t : ℝ) (ht : 0 ≤ t) (f g : Equiv.Perm (X d l) → ℝ)
    (hfg : ∀ σ, f σ ≤ g σ) :
    avg d l t f ≤ avg d l t g := by
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply Summable.tsum_le_tsum _ (summable_avg_term d l t f) (summable_avg_term d l t g)
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (fun e _ => hfg (net d l n e))

theorem avg_le_const (d l : ℕ) (t c : ℝ) (ht : 0 ≤ t) (f : Equiv.Perm (X d l) → ℝ)
    (hf : ∀ σ, f σ ≤ c) :
    avg d l t f ≤ c := by
  calc avg d l t f ≤ avg d l t (fun _ => c) := avg_mono d l t ht f (fun _ => c) hf
    _ = c := avg_const d l t c

/-! ### Translation invariance of `avg` and `arcDiscrep` -/

def shiftPerm (d l : ℕ) (z : X d l) : Equiv.Perm (X d l) := Equiv.addRight z

theorem step_shift (d l : ℕ) (z : X d l) (e : E d l) :
    shiftPerm d l z * step d l e * (shiftPerm d l z)⁻¹ = step d l (e.1 + z, e.2) := by
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, shiftPerm, step, Equiv.coe_addRight]
  have hinv : (Equiv.addRight z)⁻¹ x = x - z := by
    simp [Equiv.Perm.inv_def, sub_eq_add_neg]
  rw [hinv]
  have h1 : (fun i => (e.1 + z) i + if i = e.2 then 1 else 0) =
      (fun i => e.1 i + if i = e.2 then 1 else 0) + z := by
    funext i
    simp [Pi.add_apply]
    ring
  rw [h1]
  by_cases hxz : x - z = e.1
  · have hx : x = e.1 + z := eq_add_of_sub_eq hxz
    rw [hxz, Equiv.swap_apply_left, hx, Equiv.swap_apply_left]
  · have hx1 : x ≠ e.1 + z := fun h => hxz (by rw [h]; simp)
    by_cases hxz2 : x - z = fun i => e.1 i + if i = e.2 then 1 else 0
    · have hx2 : x = (fun i => e.1 i + if i = e.2 then 1 else 0) + z := eq_add_of_sub_eq hxz2
      rw [hxz2, Equiv.swap_apply_right, hx2, Equiv.swap_apply_right]
    · have hx2 : x ≠ (fun i => e.1 i + if i = e.2 then 1 else 0) + z :=
        fun h => hxz2 (by rw [h]; simp)
      rw [Equiv.swap_apply_of_ne_of_ne hxz hxz2, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
        sub_add_cancel]

theorem net_shift (d l n : ℕ) (z : X d l) (e : Fin n → E d l) :
    shiftPerm d l z * net d l n e * (shiftPerm d l z)⁻¹ =
      net d l n (fun k => ((e k).1 + z, (e k).2)) := by
  unfold net
  have hconj : ∀ L : List (E d l),
      shiftPerm d l z * (L.map (step d l)).prod * (shiftPerm d l z)⁻¹ =
        (L.map (fun a => step d l (a.1 + z, a.2))).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← step_shift d l z a, ← ih]
      group
  have h := hconj ((List.finRange n).map e)
  simpa [List.map_map, Function.comp_def] using h

theorem avg_conj_shift (d l : ℕ) (t : ℝ) (z : X d l) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => f (shiftPerm d l z * σ * (shiftPerm d l z)⁻¹)) = avg d l t f := by
  unfold avg
  congr 1
  apply tsum_congr
  intro n
  congr 1
  let eqv : (Fin n → E d l) ≃ (Fin n → E d l) :=
    Equiv.piCongrRight (fun _ => (Equiv.addRight z).prodCongr (Equiv.refl (Fin d)))
  conv_rhs => rw [← Equiv.sum_comp eqv]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rw [net_shift]
  exact congrArg f (congrArg (net d l n) (funext fun k => rfl))

theorem len_conj_shift (d l : ℕ) (z : X d l) (σ : Equiv.Perm (X d l)) (x : X d l) :
    len d l (shiftPerm d l z * σ * (shiftPerm d l z)⁻¹) (x + z) = len d l σ x := by
  have hiter : ∀ k : ℕ,
      Nat.iterate (↑(shiftPerm d l z * σ * (shiftPerm d l z)⁻¹) : X d l → X d l) k (x + z) =
        Nat.iterate (σ : X d l → X d l) k x + z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [shiftPerm]
  unfold len
  congr 1
  apply List.filter_congr
  intro j _
  simp only [decide_eq_decide, hiter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, add_right_cancel h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩

theorem arcDiscrep_conj_shift (d l r : ℕ) (z : X d l) (σ : Equiv.Perm (X d l)) :
    arcDiscrep d l r z (shiftPerm d l z * σ * (shiftPerm d l z)⁻¹) = arcDiscrep d l r 0 σ := by
  unfold arcDiscrep
  congr 1
  ext t
  simp only [Set.mem_setOf_eq]
  have hcard : ∀ (x : X d l) (n : ℕ),
      (arc d l (shiftPerm d l z * σ * (shiftPerm d l z)⁻¹) (x + z) n ∩ box d l z r).card =
        (arc d l σ x n ∩ box d l 0 r).card := by
    intro x n
    have hiter : ∀ k : ℕ,
        Nat.iterate (↑(shiftPerm d l z * σ * (shiftPerm d l z)⁻¹) : X d l → X d l) k (x + z) =
          Nat.iterate (σ : X d l → X d l) k x + z := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [shiftPerm]
    let e : X d l ≃ X d l := Equiv.addRight z
    have hmap : arc d l (shiftPerm d l z * σ * (shiftPerm d l z)⁻¹) (x + z) n ∩ box d l z r =
        (arc d l σ x n ∩ box d l 0 r).map e.toEmbedding := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply, e, Equiv.coe_addRight,
        arc, box, Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hbox⟩
        refine ⟨Nat.iterate (σ : X d l → X d l) k x, ⟨⟨k, hk, rfl⟩, ?_⟩, (hiter k).symm⟩
        intro i
        have hi := hbox i
        rw [hiter k] at hi
        simpa using hi
      · rintro ⟨u, ⟨⟨k, hk, rfl⟩, hbox⟩, rfl⟩
        refine ⟨⟨k, hk, hiter k⟩, ?_⟩
        intro i
        simpa using hbox i
    rw [hmap, Finset.card_map]
  constructor
  · rintro ⟨y, n, hn, rfl⟩
    refine ⟨y - z, n, ?_, ?_⟩
    · have := len_conj_shift d l z σ (y - z)
      rw [sub_add_cancel] at this
      omega
    · have := hcard (y - z) n
      rw [sub_add_cancel] at this
      rw [this]
  · rintro ⟨x, n, hn, rfl⟩
    refine ⟨x + z, n, ?_, ?_⟩
    · rw [len_conj_shift]
      exact hn
    · rw [hcard]

theorem avg_arcDiscrep_eq_zero (d l r : ℕ) (t : ℝ) (z : X d l) :
    avg d l t (arcDiscrep d l r z) = avg d l t (arcDiscrep d l r 0) := by
  rw [← avg_conj_shift d l t z (arcDiscrep d l r z)]
  congr 1
  funext σ
  exact arcDiscrep_conj_shift d l r z σ

/-! ### Discrete-time `N`-slice Bernoulli(`β / N`) switch network -/

noncomputable def edgeEnum (d l : ℕ) : Fin (d * V d l) ≃ E d l :=
  (Fintype.equivFinOfCardEq (card_E d l)).symm

abbrev SwitchCfg (d l N : ℕ) : Type := Fin N → Fin (d * V d l) → Bool

def bernWeight (d l N : ℕ) (p : ℝ) (ω : SwitchCfg d l N) : ℝ :=
  ∏ s : Fin N, ∏ j : Fin (d * V d l), if ω s j then p else 1 - p

noncomputable def slicePerm (d l N : ℕ) (ω : SwitchCfg d l N) (s : Fin N) : Equiv.Perm (X d l) :=
  ((List.finRange (d * V d l)).map
    (fun j => if ω s j then step d l (edgeEnum d l j) else 1)).prod

noncomputable def permOf (d l N : ℕ) (ω : SwitchCfg d l N) : Equiv.Perm (X d l) :=
  ((List.finRange N).map (slicePerm d l N ω)).prod

noncomputable def discAvg (d l N : ℕ) (β : ℝ) (f : Equiv.Perm (X d l) → ℝ) : ℝ :=
  ∑ ω : SwitchCfg d l N, bernWeight d l N (β / (N : ℝ)) ω * f (permOf d l N ω)

theorem bernWeight_nonneg (d l N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : SwitchCfg d l N) : 0 ≤ bernWeight d l N p ω := by
  unfold bernWeight
  apply Finset.prod_nonneg
  intro s _
  apply Finset.prod_nonneg
  intro j _
  split_ifs <;> linarith

theorem sum_bernWeight_eq_one (d l N : ℕ) (p : ℝ) :
    ∑ ω : SwitchCfg d l N, bernWeight d l N p ω = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (row : Fin (d * V d l) → Bool) =>
    ∏ j : Fin (d * V d l), if row j then p else 1 - p)]
  apply Finset.prod_eq_one
  intro s _
  rw [← Fintype.prod_sum (fun (_ : Fin (d * V d l)) (b : Bool) => if b then p else 1 - p)]
  apply Finset.prod_eq_one
  intro j _
  simp [Fintype.sum_bool]

theorem discAvg_const (d l N : ℕ) (β c : ℝ) :
    discAvg d l N β (fun _ => c) = c := by
  unfold discAvg
  rw [← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]

theorem discAvg_mono (d l N : ℕ) (β : ℝ) (h0 : 0 ≤ β) (hN : β ≤ (N : ℝ))
    (f g : Equiv.Perm (X d l) → ℝ) (hfg : ∀ σ, f σ ≤ g σ) :
    discAvg d l N β f ≤ discAvg d l N β g := by
  unfold discAvg
  apply Finset.sum_le_sum
  intro ω _
  have hp0 : 0 ≤ β / (N : ℝ) := div_nonneg h0 (Nat.cast_nonneg N)
  have hp1 : β / (N : ℝ) ≤ 1 := by
    by_cases hNz : (N : ℝ) = 0
    · rw [hNz, div_zero]; norm_num
    · exact (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hNz))).mpr hN
  exact mul_le_mul_of_nonneg_left (hfg _) (bernWeight_nonneg d l N _ hp0 hp1 ω)

/-! ### Poisson limit: `discAvg d l N β f → avg d l β f` as `N → ∞` -/

private def sliceActiveCount (d l N : ℕ) (ω : SwitchCfg d l N) (s : Fin N) : ℕ :=
  (Finset.univ.filter (fun j : Fin (d * V d l) => ω s j = true)).card

private def isGoodCfg (d l N : ℕ) (ω : SwitchCfg d l N) : Prop :=
  ∀ s : Fin N, sliceActiveCount d l N ω s ≤ 1

private instance (d l N : ℕ) : DecidablePred (isGoodCfg d l N) := fun ω =>
  Fintype.decidableForallFintype

private def activeSlices (d l N : ℕ) (ω : SwitchCfg d l N) : Finset (Fin N) :=
  Finset.univ.filter (fun s : Fin N => sliceActiveCount d l N ω s = 1)

private theorem slicePerm_eq_one_of_zero (d l N : ℕ) (ω : SwitchCfg d l N) (s : Fin N)
    (h0 : sliceActiveCount d l N ω s = 0) : slicePerm d l N ω s = 1 := by
  unfold slicePerm
  have hfalse : ∀ j : Fin (d * V d l), ω s j = false := by
    intro j
    cases hj : ω s j with
    | false => rfl
    | true =>
      have hmem : j ∈ Finset.univ.filter (fun j => ω s j = true) := by simp [hj]
      have hpos : 0 < sliceActiveCount d l N ω s := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
  have hmap : ((List.finRange (d * V d l)).map
      (fun j => if ω s j then step d l (edgeEnum d l j) else 1)) =
      List.replicate (d * V d l) (1 : Equiv.Perm (X d l)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [hfalse]
  rw [hmap, List.prod_replicate, one_pow]

private theorem slicePerm_eq_step_of_one (d l N : ℕ) (ω : SwitchCfg d l N) (s : Fin N)
    (j₀ : Fin (d * V d l)) (hj₀ : ω s j₀ = true)
    (huniq : ∀ j : Fin (d * V d l), ω s j = true → j = j₀) :
    slicePerm d l N ω s = step d l (edgeEnum d l j₀) := by
  unfold slicePerm
  have hprod : ∀ (L : List (Fin (d * V d l))), L.Nodup → j₀ ∈ L →
      (L.map (fun j => if ω s j then step d l (edgeEnum d l j) else 1)).prod =
        step d l (edgeEnum d l j₀) := by
    intro L hnd hmem
    induction L with
    | nil => simp at hmem
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons]
      by_cases ha : a = j₀
      · subst ha
        rw [if_pos hj₀]
        have hrest : (rest.map (fun j => if ω s j then step d l (edgeEnum d l j) else 1)).prod = 1 := by
          apply List.prod_eq_one
          intro g hg
          rw [List.mem_map] at hg
          rcases hg with ⟨b, hb, rfl⟩
          split_ifs with hbt
          · exact absurd (huniq b hbt ▸ hb) hnd.1
          · rfl
        rw [hrest, mul_one]
      · have haf : ω s a = false := by
          cases h : ω s a with
          | false => rfl
          | true => exact absurd (huniq a h) ha
        rw [haf, if_neg Bool.false_ne_true, one_mul]
        exact ih hnd.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm ha))
  exact hprod (List.finRange (d * V d l)) (List.nodup_finRange _) (List.mem_finRange j₀)

private theorem bernWeight_of_good (d l N : ℕ) (p : ℝ) (ω : SwitchCfg d l N)
    (hgood : isGoodCfg d l N ω) :
    bernWeight d l N p ω =
      p ^ (activeSlices d l N ω).card *
        (1 - p) ^ (N * (d * V d l) - (activeSlices d l N ω).card) := by
  let K := d * V d l
  have hcard_le : (activeSlices d l N ω).card ≤ N := by
    calc (activeSlices d l N ω).card ≤ (Finset.univ : Finset (Fin N)).card :=
          Finset.card_le_univ _
      _ = N := Fintype.card_fin N
  have hslice_prod : ∀ s : Fin N,
      (∏ j : Fin K, if ω s j then p else 1 - p) =
        if s ∈ activeSlices d l N ω then p * (1 - p) ^ (K - 1) else (1 - p) ^ K := by
    intro s
    have hle := hgood s
    by_cases hs : s ∈ activeSlices d l N ω
    · rw [if_pos hs]
      have h1 : sliceActiveCount d l N ω s = 1 := by
        simpa [activeSlices] using hs
      obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp h1
      have hj₀t : ω s j₀ = true := by
        have : j₀ ∈ Finset.univ.filter (fun j => ω s j = true) := by rw [hj₀eq]; simp
        simpa using this
      have hother : ∀ j : Fin K, j ≠ j₀ → ω s j = false := by
        intro j hne
        cases hj : ω s j with
        | false => rfl
        | true =>
          have : j ∈ Finset.univ.filter (fun j => ω s j = true) := by simp [hj]
          rw [hj₀eq, Finset.mem_singleton] at this
          exact absurd this hne
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      rw [if_pos hj₀t]
      congr 1
      calc ∏ j ∈ Finset.univ.erase j₀, (if ω s j then p else 1 - p)
          = ∏ _j ∈ Finset.univ.erase j₀, (1 - p) := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [hother j (Finset.ne_of_mem_erase hj)]
            simp
        _ = (1 - p) ^ (Finset.univ.erase j₀).card := Finset.prod_const _
        _ = (1 - p) ^ (K - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hs]
      have h0 : sliceActiveCount d l N ω s = 0 := by
        have hne1 : sliceActiveCount d l N ω s ≠ 1 := by simpa [activeSlices] using hs
        omega
      have hall : ∀ j : Fin K, ω s j = false := by
        intro j
        cases hj : ω s j with
        | false => rfl
        | true =>
          have : 0 < sliceActiveCount d l N ω s := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
          omega
      calc ∏ j : Fin K, (if ω s j then p else 1 - p)
          = ∏ _j : Fin K, (1 - p) := by
            apply Finset.prod_congr rfl
            intro j _
            rw [hall j]; simp
        _ = (1 - p) ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold bernWeight
  change (∏ s : Fin N, ∏ j : Fin K, if ω s j then p else 1 - p) = _
  simp_rw [hslice_prod]
  rw [Finset.prod_ite]
  have h1 : (∏ _s ∈ Finset.univ.filter (fun s => s ∈ activeSlices d l N ω), p * (1 - p) ^ (K - 1)) =
      (p * (1 - p) ^ (K - 1)) ^ (activeSlices d l N ω).card := by
    rw [Finset.prod_const]
    congr 1
    have hfilt : Finset.univ.filter (fun s => s ∈ activeSlices d l N ω) = activeSlices d l N ω := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt]
  have h2 : (∏ _s ∈ Finset.univ.filter (fun s => s ∉ activeSlices d l N ω), (1 - p) ^ K) =
      ((1 - p) ^ K) ^ (N - (activeSlices d l N ω).card) := by
    rw [Finset.prod_const]
    congr 1
    have hc : (Finset.univ.filter (fun s : Fin N => s ∉ activeSlices d l N ω)).card =
        (Finset.univ \ activeSlices d l N ω).card := by
      congr 1; ext s; simp
    rw [hc, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  congr 2
  change (K - 1) * (activeSlices d l N ω).card + K * (N - (activeSlices d l N ω).card) =
    N * K - (activeSlices d l N ω).card
  by_cases hK : K = 0
  · have hno : (activeSlices d l N ω).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      have h1' : sliceActiveCount d l N ω s = 1 := by simpa [activeSlices] using hs
      have hle' : sliceActiveCount d l N ω s ≤ K := by
        simpa [sliceActiveCount, K] using Finset.card_le_univ (Finset.univ.filter (fun j : Fin K => ω s j = true))
      omega
    rw [hK, hno]; simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    zify [hcard_le, hK1, Nat.le_mul_of_pos_right N hK1,
      show (activeSlices d l N ω).card ≤ N * K from hcard_le.trans (Nat.le_mul_of_pos_right N hK1)]
    ring

private theorem sum_bad_bernWeight_le (d l N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ω ∈ Finset.univ.filter (fun ω : SwitchCfg d l N => ¬ isGoodCfg d l N ω),
      bernWeight d l N p ω ≤ (N : ℝ) * ((d * V d l : ℕ) : ℝ) ^ 2 * p ^ 2 := by
  let K := d * V d l
  have hsingle : ∀ (s : Fin N) (j₁ j₂ : Fin K), j₁ ≠ j₂ →
      ∑ ω ∈ Finset.univ.filter (fun ω : SwitchCfg d l N => ω s j₁ = true ∧ ω s j₂ = true),
        bernWeight d l N p ω = p ^ 2 := by
    intro s j₁ j₂ hne
    have hind : ∀ ω : SwitchCfg d l N,
        (if ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0) =
          ∏ s' : Fin N, ∏ j' : Fin K,
            if s' = s ∧ (j' = j₁ ∨ j' = j₂) then (if ω s' j' then p else 0)
            else (if ω s' j' then p else 1 - p) := by
      intro ω
      by_cases h : ω s j₁ = true ∧ ω s j₂ = true
      · rw [if_pos h]
        unfold bernWeight
        apply Finset.prod_congr rfl
        intro s' _
        apply Finset.prod_congr rfl
        intro j' _
        by_cases hcond : s' = s ∧ (j' = j₁ ∨ j' = j₂)
        · rw [if_pos hcond]
          have htrue : ω s' j' = true := by
            rcases hcond with ⟨rfl, rfl | rfl⟩
            · exact h.1
            · exact h.2
          rw [htrue]; simp
        · rw [if_neg hcond]
      · rw [if_neg h]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ s)
        by_cases h1 : ω s j₁ = true
        · have h2 : ω s j₂ = false := by
            cases hj2 : ω s j₂ with
            | false => rfl
            | true => exact absurd ⟨h1, hj2⟩ h
          apply Finset.prod_eq_zero (Finset.mem_univ j₂)
          simp [h2]
        · have h1f : ω s j₁ = false := by
            cases hj1 : ω s j₁ with
            | false => rfl
            | true => exact absurd hj1 h1
          apply Finset.prod_eq_zero (Finset.mem_univ j₁)
          simp [h1f]
    rw [Finset.sum_filter]
    simp_rw [hind]
    rw [← Fintype.prod_sum (fun (s' : Fin N) (row : Fin K → Bool) => ∏ j' : Fin K,
        if s' = s ∧ (j' = j₁ ∨ j' = j₂) then (if row j' then p else 0)
        else (if row j' then p else 1 - p))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    have hother_s : ∀ s' ∈ Finset.univ.erase s,
        (∑ f : Fin K → Bool, ∏ j' : Fin K,
          if s' = s ∧ (j' = j₁ ∨ j' = j₂) then (if f j' then p else 0)
          else (if f j' then p else 1 - p)) = 1 := by
      intro s' hs'
      have hsne : s' ≠ s := Finset.ne_of_mem_erase hs'
      simp only [hsne, false_and, ↓reduceIte]
      rw [← Fintype.prod_sum (fun (_ : Fin K) (b : Bool) => if b then p else 1 - p)]
      apply Finset.prod_eq_one
      intro j' _
      simp [Fintype.sum_bool]
    rw [Finset.prod_eq_one hother_s, mul_one]
    simp only [true_and]
    rw [← Fintype.prod_sum (fun (j' : Fin K) (b : Bool) =>
        if j' = j₁ ∨ j' = j₂ then (if b then p else 0) else (if b then p else 1 - p))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
    have hj2mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj2mem]
    have hrest : ∀ j' ∈ (Finset.univ.erase j₁).erase j₂,
        (∑ b : Bool, if j' = j₁ ∨ j' = j₂ then (if b then p else 0) else (if b then p else 1 - p)) = 1 := by
      intro j' hj'
      have hne2 : j' ≠ j₂ := Finset.ne_of_mem_erase hj'
      have hne1 : j' ≠ j₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj')
      simp [hne1, hne2, Fintype.sum_bool]
    rw [Finset.prod_eq_one hrest, mul_one]
    simp [Fintype.sum_bool, sq]
  have hcover : ∀ ω : SwitchCfg d l N, ¬ isGoodCfg d l N ω →
      ∃ s : Fin N, ∃ j₁ : Fin K, ∃ j₂ : Fin K, j₁ ≠ j₂ ∧ ω s j₁ = true ∧ ω s j₂ = true := by
    intro ω hbad
    unfold isGoodCfg at hbad
    push_neg at hbad
    obtain ⟨s, hs⟩ := hbad
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact ⟨s, j₁, j₂, hne, hj₁, hj₂⟩
  calc ∑ ω ∈ Finset.univ.filter (fun ω : SwitchCfg d l N => ¬ isGoodCfg d l N ω),
        bernWeight d l N p ω
      ≤ ∑ ω : SwitchCfg d l N,
          ∑ s : Fin N, ∑ j₁ : Fin K, ∑ j₂ : Fin K,
            if j₁ ≠ j₂ ∧ ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro ω _
        by_cases hbad : ¬ isGoodCfg d l N ω
        · rw [if_pos hbad]
          obtain ⟨s₀, j₁₀, j₂₀, hne, h1, h2⟩ := hcover ω hbad
          have hnn : ∀ s : Fin N, ∀ j₁ j₂ : Fin K,
              0 ≤ (if j₁ ≠ j₂ ∧ ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0) := by
            intro s j₁ j₂
            split_ifs
            · exact bernWeight_nonneg d l N p hp0 hp1 ω
            · exact le_rfl
          calc bernWeight d l N p ω
              = (if j₁₀ ≠ j₂₀ ∧ ω s₀ j₁₀ = true ∧ ω s₀ j₂₀ = true then bernWeight d l N p ω else 0) := by
                rw [if_pos ⟨hne, h1, h2⟩]
            _ ≤ ∑ j₂ : Fin K,
                if j₁₀ ≠ j₂ ∧ ω s₀ j₁₀ = true ∧ ω s₀ j₂ = true then bernWeight d l N p ω else 0 :=
                Finset.single_le_sum (fun j₂ _ => hnn s₀ j₁₀ j₂) (Finset.mem_univ j₂₀)
            _ ≤ ∑ j₁ : Fin K, ∑ j₂ : Fin K,
                if j₁ ≠ j₂ ∧ ω s₀ j₁ = true ∧ ω s₀ j₂ = true then bernWeight d l N p ω else 0 :=
                Finset.single_le_sum (fun j₁ _ => Finset.sum_nonneg (fun j₂ _ => hnn s₀ j₁ j₂))
                  (Finset.mem_univ j₁₀)
            _ ≤ ∑ s : Fin N, ∑ j₁ : Fin K, ∑ j₂ : Fin K,
                if j₁ ≠ j₂ ∧ ω s j₁ = true ∧ ω s j₂ = true then bernWeight d l N p ω else 0 :=
                Finset.single_le_sum
                  (fun s _ => Finset.sum_nonneg (fun j₁ _ => Finset.sum_nonneg (fun j₂ _ => hnn s j₁ j₂)))
                  (Finset.mem_univ s₀)
        · rw [if_neg hbad]
          apply Finset.sum_nonneg; intro s _
          apply Finset.sum_nonneg; intro j₁ _
          apply Finset.sum_nonneg; intro j₂ _
          split_ifs
          · exact bernWeight_nonneg d l N p hp0 hp1 ω
          · exact le_rfl
    _ = ∑ s : Fin N, ∑ j₁ : Fin K, ∑ j₂ : Fin K,
          if j₁ ≠ j₂ then
            ∑ ω ∈ Finset.univ.filter (fun ω : SwitchCfg d l N => ω s j₁ = true ∧ ω s j₂ = true),
              bernWeight d l N p ω
          else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₂ _
        by_cases hne : j₁ ≠ j₂
        · rw [if_pos hne, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro ω _
          simp [hne]
        · rw [if_neg hne]
          apply Finset.sum_eq_zero; intro ω _
          simp [hne]
    _ ≤ ∑ _s : Fin N, ∑ _j₁ : Fin K, ∑ _j₂ : Fin K, p ^ 2 := by
        apply Finset.sum_le_sum; intro s _
        apply Finset.sum_le_sum; intro j₁ _
        apply Finset.sum_le_sum; intro j₂ _
        by_cases hne : j₁ ≠ j₂
        · rw [if_pos hne, hsingle s j₁ j₂ hne]
        · rw [if_neg hne]; positivity
    _ = (N : ℝ) * (K : ℝ) ^ 2 * p ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

private theorem sum_good_discAvg (d l N : ℕ) (p : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    ∑ ω ∈ Finset.univ.filter (isGoodCfg d l N),
      bernWeight d l N p ω * f (permOf d l N ω) =
    ∑ n ∈ Finset.range (N + 1),
      (Nat.choose N n : ℝ) * p ^ n * (1 - p) ^ (N * (d * V d l) - n) *
        ∑ e : Fin n → E d l, f (net d l n e) := by
  classical
  let K := d * V d l
  -- Partition good configurations by the set S of active slices (card n ≤ N)
  have hpart :
      ∑ ω ∈ Finset.univ.filter (isGoodCfg d l N),
        bernWeight d l N p ω * f (permOf d l N ω) =
      ∑ S : Finset (Fin N),
        ∑ ω ∈ Finset.univ.filter (fun ω : SwitchCfg d l N =>
            isGoodCfg d l N ω ∧ activeSlices d l N ω = S),
          bernWeight d l N p ω * f (permOf d l N ω) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨activeSlices d l N ω, h, rfl⟩
      · rintro ⟨_, h, _⟩; exact h
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  -- Evaluate the inner sum for a fixed active-slice set S of size n
  have hS : ∀ S : Finset (Fin N),
      ∑ ω ∈ Finset.univ.filter (fun ω : SwitchCfg d l N =>
          isGoodCfg d l N ω ∧ activeSlices d l N ω = S),
        bernWeight d l N p ω * f (permOf d l N ω) =
      p ^ S.card * (1 - p) ^ (N * K - S.card) *
        ∑ e : Fin S.card → E d l, f (net d l S.card e) := by
    intro S
    let n := S.card
    let iso : Fin n ≃o S := S.orderIsoOfFin rfl
    -- Build bijection between (Fin n → E d l) and good configs with activeSlices = S
    let mkCfg : (Fin n → E d l) → SwitchCfg d l N := fun e s j =>
      if h : s ∈ S then
        decide (j = (edgeEnum d l).symm (e (iso.symm ⟨s, h⟩)))
      else false
    have hmk_good : ∀ e : Fin n → E d l,
        isGoodCfg d l N (mkCfg e) ∧ activeSlices d l N (mkCfg e) = S := by
      intro e
      have hcnt : ∀ s : Fin N, sliceActiveCount d l N (mkCfg e) s = if s ∈ S then 1 else 0 := by
        intro s
        by_cases hs : s ∈ S
        · rw [if_pos hs]
          unfold sliceActiveCount
          have hf : Finset.univ.filter (fun j : Fin K => mkCfg e s j = true) =
              {(edgeEnum d l).symm (e (iso.symm ⟨s, hs⟩))} := by
            ext j
            simp [mkCfg, hs]
          rw [hf, Finset.card_singleton]
        · rw [if_neg hs]
          unfold sliceActiveCount
          have hf : Finset.univ.filter (fun j : Fin K => mkCfg e s j = true) = ∅ := by
            ext j
            simp [mkCfg, hs]
          rw [hf, Finset.card_empty]
      constructor
      · intro s
        rw [hcnt s]
        split_ifs <;> omega
      · ext s
        simp [activeSlices, hcnt s]
    have hmk_perm : ∀ e : Fin n → E d l, permOf d l N (mkCfg e) = net d l n e := by
      intro e
      unfold permOf net
      have hfilter_prod : ∀ (L : List (Fin N)),
          (L.map (slicePerm d l N (mkCfg e))).prod =
            ((L.filter (fun s => decide (s ∈ S))).map (slicePerm d l N (mkCfg e))).prod := by
        intro L
        induction L with
        | nil => simp
        | cons s rest ih =>
          simp only [List.map_cons, List.prod_cons, List.filter_cons]
          by_cases hs : s ∈ S
          · simp [hs, ih]
          · have h0 : sliceActiveCount d l N (mkCfg e) s = 0 := by
              unfold sliceActiveCount
              have : Finset.univ.filter (fun j : Fin K => mkCfg e s j = true) = ∅ := by
                ext j; simp [mkCfg, hs]
              rw [this, Finset.card_empty]
            rw [slicePerm_eq_one_of_zero d l N (mkCfg e) s h0, one_mul]
            simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ih
      rw [hfilter_prod]
      have hlist : (List.finRange N).filter (fun s => decide (s ∈ S)) =
          (List.finRange n).map (fun i => (iso i : Fin N)) := by
        have h1 : ((List.finRange N).filter (fun s => decide (s ∈ S))).Pairwise (· < ·) :=
          (List.pairwise_lt_finRange N).filter _
        have h2 : ((List.finRange n).map (fun i => (iso i : Fin N))).Pairwise (· < ·) := by
          rw [List.pairwise_map]
          exact (List.pairwise_lt_finRange n).imp (fun h => iso.strictMono h)
        have huniq_sorted : ∀ L₁ L₂ : List (Fin N),
            L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
          intro L₁
          induction L₁ with
          | nil =>
            intro L₂ _ _ hiff
            cases L₂ with
            | nil => rfl
            | cons y ys => exact absurd ((hiff y).mpr List.mem_cons_self) (by simp)
          | cons x xs ihL =>
            intro L₂ hp1 hp2 hiff
            cases L₂ with
            | nil => exact absurd ((hiff x).mp List.mem_cons_self) (by simp)
            | cons y ys =>
              have hxy : x = y := by
                have hx2 : x ∈ y :: ys := (hiff x).mp List.mem_cons_self
                have hy1 : y ∈ x :: xs := (hiff y).mpr List.mem_cons_self
                rcases List.mem_cons.mp hx2 with rfl | hxs
                · rfl
                · rcases List.mem_cons.mp hy1 with rfl | hys
                  · rfl
                  · have hlt1 : y < x := (List.pairwise_cons.mp hp2).1 x hxs
                    have hlt2 : x < y := (List.pairwise_cons.mp hp1).1 y hys
                    exact absurd (lt_trans hlt1 hlt2) (lt_irrefl y)
              subst hxy
              congr 1
              apply ihL ys (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
              intro z
              have hmem := hiff z
              have hnx : x ∉ xs := fun hx => lt_irrefl x ((List.pairwise_cons.mp hp1).1 x hx)
              have hny : x ∉ ys := fun hx => lt_irrefl x ((List.pairwise_cons.mp hp2).1 x hx)
              constructor
              · intro hz
                have hne : z ≠ x := fun h => hnx (h ▸ hz)
                exact (List.mem_cons.mp (hmem.mp (List.mem_cons_of_mem x hz))).resolve_left hne
              · intro hz
                have hne : z ≠ x := fun h => hny (h ▸ hz)
                exact (List.mem_cons.mp (hmem.mpr (List.mem_cons_of_mem x hz))).resolve_left hne
        apply huniq_sorted _ _ h1 h2
        intro s
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
        constructor
        · intro hs
          refine ⟨iso.symm ⟨s, hs⟩, ?_⟩
          exact congrArg Subtype.val (iso.apply_symm_apply ⟨s, hs⟩)
        · rintro ⟨i, rfl⟩
          exact (iso i).property
      rw [hlist, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      have hs : (iso i : Fin N) ∈ S := (iso i).property
      have hsym : iso.symm ⟨(iso i : Fin N), hs⟩ = i := iso.symm_apply_apply i
      have hstep := slicePerm_eq_step_of_one d l N (mkCfg e) (iso i : Fin N) ((edgeEnum d l).symm (e i))
        (by simp [mkCfg, hs, hsym])
        (by intro j hj; simp [mkCfg, hs, hsym] at hj; exact hj)
      rw [hstep, Equiv.apply_symm_apply]
    have hbij : ∑ ω ∈ Finset.univ.filter (fun ω : SwitchCfg d l N =>
          isGoodCfg d l N ω ∧ activeSlices d l N ω = S),
        bernWeight d l N p ω * f (permOf d l N ω) =
        ∑ e : Fin n → E d l, bernWeight d l N p (mkCfg e) * f (permOf d l N (mkCfg e)) := by
      symm
      apply Finset.sum_nbij mkCfg
      · intro e _
        simp [hmk_good e]
      · intro e₁ _ e₂ _ heq
        funext i
        have hs : (iso i : Fin N) ∈ S := (iso i).property
        have hsym : iso.symm ⟨(iso i : Fin N), hs⟩ = i := iso.symm_apply_apply i
        have hval := congrFun (congrFun heq (iso i : Fin N)) ((edgeEnum d l).symm (e₁ i))
        simp [mkCfg, hs, hsym] at hval
        exact hval
      · intro ω hω
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        have hex : ∀ i : Fin n, ∃ j : Fin K, ω (iso i : Fin N) j = true ∧
            ∀ j' : Fin K, ω (iso i : Fin N) j' = true → j' = j := by
          intro i
          have hs : (iso i : Fin N) ∈ activeSlices d l N ω := by
            rw [hω.2]; exact (iso i).property
          have h1 : sliceActiveCount d l N ω (iso i : Fin N) = 1 := by simpa [activeSlices] using hs
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          refine ⟨j, ?_, ?_⟩
          · have : j ∈ Finset.univ.filter (fun j' => ω (iso i : Fin N) j' = true) := by rw [hj]; simp
            simpa using this
          · intro j' hj'
            have : j' ∈ Finset.univ.filter (fun j'' => ω (iso i : Fin N) j'' = true) := by simp [hj']
            rw [hj, Finset.mem_singleton] at this
            exact this
        let e : Fin n → E d l := fun i => edgeEnum d l (Classical.choose (hex i))
        refine ⟨e, Finset.mem_coe.mpr (Finset.mem_univ e), ?_⟩
        funext s j
        by_cases hs : s ∈ S
        · let i := iso.symm ⟨s, hs⟩
          have his : (iso i : Fin N) = s :=
            congrArg Subtype.val (iso.apply_symm_apply ⟨s, hs⟩)
          have hspec := Classical.choose_spec (hex i)
          have hspec1 : ω s (Classical.choose (hex i)) = true := by
            rw [← his]; exact hspec.1
          have hspec2 : ∀ j' : Fin K, ω s j' = true → j' = Classical.choose (hex i) := by
            intro j' hj'
            exact hspec.2 j' (by rwa [his])
          simp only [mkCfg, hs, ↓reduceDIte, e, Equiv.symm_apply_apply]
          cases hωj : ω s j with
          | true =>
            have hj := hspec2 j hωj
            simp only [hj, decide_eq_true_eq]
          | false =>
            have hne : j ≠ Classical.choose (hex i) := by
              intro heq; rw [heq, hspec1] at hωj; simp at hωj
            simp only [decide_eq_false_iff_not]
            exact hne
        · simp only [mkCfg, hs, ↓reduceDIte]
          have hnot : s ∉ activeSlices d l N ω := by rw [hω.2]; exact hs
          have hle := hω.1 s
          have hne1 : sliceActiveCount d l N ω s ≠ 1 := by simpa [activeSlices] using hnot
          have h0 : sliceActiveCount d l N ω s = 0 := by omega
          cases hωj : ω s j with
          | false => rfl
          | true =>
            have hpos : 0 < sliceActiveCount d l N ω s := Finset.card_pos.mpr ⟨j, by simp [hωj]⟩
            omega
      · intro _ _; rfl
    rw [hbij, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [bernWeight_of_good d l N p (mkCfg e) (hmk_good e).1, (hmk_good e).2, hmk_perm e]
  simp_rw [hS]
  -- Group Finset (Fin N) by cardinality n ∈ range (N + 1)
  have hgroup :
      ∑ S : Finset (Fin N),
        p ^ S.card * (1 - p) ^ (N * K - S.card) * ∑ e : Fin S.card → E d l, f (net d l S.card e) =
      ∑ n ∈ Finset.range (N + 1),
        ∑ S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N)),
          p ^ n * (1 - p) ^ (N * K - n) * ∑ e : Fin n → E d l, f (net d l n e) := by
    have h1 : (Finset.univ : Finset (Finset (Fin N))) =
        (Finset.range (N + 1)).biUnion (fun n => Finset.powersetCard n Finset.univ) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      refine ⟨S.card, ?_, rfl⟩
      have := S.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    conv_lhs => rw [h1]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro S hS
      have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
      subst hcard
      rfl
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S ha hb
      have h1' := (Finset.mem_powersetCard.mp ha).2
      have h2' := (Finset.mem_powersetCard.mp hb).2
      exact hab (h1'.symm.trans h2')
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem tendsto_one_sub_div_pow_exp (β : ℝ) :
    Filter.Tendsto (fun N : ℕ => (1 - β / (N : ℝ)) ^ N) Filter.atTop (nhds (Real.exp (-β))) := by
  have hlog_deriv : HasDerivAt Real.log 1 1 := by
    simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hslope : Filter.Tendsto (fun h : ℝ => h⁻¹ * Real.log (1 + h))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    simpa [slope_def_field, div_eq_inv_mul] using hlog_deriv.tendsto_slope_zero
  by_cases hβ : β = 0
  · subst hβ
    simp only [zero_div, sub_zero, one_pow, neg_zero, Real.exp_zero]
    exact tendsto_const_nhds
  · have hmul : Filter.Tendsto (fun N : ℕ => (N : ℝ) * Real.log (1 - β / (N : ℝ)))
        Filter.atTop (nhds (-β)) := by
      have hinv : Filter.Tendsto (fun N : ℕ => (-β) / (N : ℝ)) Filter.atTop
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact div_ne_zero (neg_ne_zero.mpr hβ) (Nat.cast_ne_zero.mpr (by omega))
      have hcomp := hslope.comp hinv
      have hmul' := hcomp.mul_const (-β)
      simp only [one_mul, Function.comp_def, Real.log_one, sub_zero] at hmul'
      refine hmul'.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : 1 + -β / (N : ℝ) = 1 - β / (N : ℝ) := by ring
      rw [hsub]
      field_simp [hNne, hβ]
    have hexp := (Real.continuous_exp.tendsto (-β)).comp hmul
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil |β| + 1)] with N hN
    have hNgt : |β| < (N : ℝ) := by
      have : (Nat.ceil |β| : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hN
      linarith [Nat.le_ceil |β|]
    have hpos : 0 < 1 - β / (N : ℝ) := by
      have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (abs_nonneg β) hNgt
      have hlt : β / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (lt_of_le_of_lt (le_abs_self β) hNgt)
      linarith
    simp only [Function.comp_def]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

private theorem tendsto_choose_div_pow (n : ℕ) :
    Filter.Tendsto (fun N : ℕ => (Nat.choose N n : ℝ) / (N : ℝ) ^ n)
      Filter.atTop (nhds (1 / (n.factorial : ℝ))) := by
  have hfac : ∀ N : ℕ, n ≤ N →
      (Nat.choose N n : ℝ) / (N : ℝ) ^ n =
        (1 / (n.factorial : ℝ)) * ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (N : ℝ)) := by
    intro N hN
    have hdesc_nat : Nat.choose N n * n.factorial = Nat.descFactorial N n := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hdesc : (Nat.choose N n : ℝ) * (n.factorial : ℝ) = (Nat.descFactorial N n : ℝ) := by
      exact_mod_cast hdesc_nat
    have hprod_desc : (Nat.descFactorial N n : ℝ) = ∏ i ∈ Finset.range n, ((N : ℝ) - (i : ℝ)) := by
      clear hdesc hdesc_nat
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega)]
        rw [Nat.cast_sub (by omega)]
        ring
    by_cases hNzero : (N : ℝ) = 0
    · have hn0 : n = 0 := by
        have : N = 0 := Nat.cast_eq_zero.mp hNzero
        omega
      subst hn0; simp
    · have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hdiv : (∏ i ∈ Finset.range n, ((N : ℝ) - (i : ℝ))) / (N : ℝ) ^ n =
          ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (N : ℝ)) := by
        have hpow : (N : ℝ) ^ n = ∏ _i ∈ Finset.range n, (N : ℝ) := by simp
        rw [hpow, ← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [sub_div, div_self hNzero]
      rw [← hdiv, ← hprod_desc, ← hdesc]
      field_simp [hfac_ne, hNzero]
  have hprod_lim : Filter.Tendsto
      (fun N : ℕ => (1 / (n.factorial : ℝ)) * ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (1 / (n.factorial : ℝ))) := by
    have h1 : ∀ m : ℕ, Filter.Tendsto
        (fun N : ℕ => ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 1) := by
      intro m
      induction m with
      | zero => simp only [Finset.range_zero, Finset.prod_empty]; exact tendsto_const_nhds
      | succ k ih =>
        simp_rw [Finset.prod_range_succ]
        have h0 : Filter.Tendsto (fun N : ℕ => (k : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hterm : Filter.Tendsto (fun N : ℕ => 1 - (k : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub h0
        simpa using ih.mul hterm
    simpa using (tendsto_const_nhds.mul (h1 n))
  refine hprod_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max n 1)] with N hN
  exact (hfac N (le_trans (le_max_left n 1) hN)).symm

private theorem choose_div_pow_le (N n : ℕ) :
    (Nat.choose N n : ℝ) / (N : ℝ) ^ n ≤ 1 / (n.factorial : ℝ) := by
  by_cases hle : n ≤ N
  · by_cases hN0 : N = 0
    · subst hN0
      have hn0 : n = 0 := by omega
      subst hn0; simp
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hdesc : Nat.choose N n * n.factorial = Nat.descFactorial N n := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hdesc_le : Nat.descFactorial N n ≤ N ^ n := Nat.descFactorial_le_pow N n
      have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [div_le_div_iff₀ (pow_pos hNpos n) hfac_pos, one_mul]
      exact_mod_cast (hdesc ▸ hdesc_le)
  · have hzero : Nat.choose N n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, zero_div]
    positivity

private theorem discAvg_coeff_tendsto (d l : ℕ) (hd : 0 < d) (β : ℝ) (hβ : 0 ≤ β)
    (a_val : ℝ) (n : ℕ) :
    Filter.Tendsto
      (fun N : ℕ => (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
        (1 - β / (N : ℝ)) ^ (N * (d * V d l) - n) * a_val)
      Filter.atTop
      (nhds (Real.exp (-(d : ℝ) * V d l * β) * (β ^ n / (n.factorial : ℝ) * a_val))) := by
  let K : ℕ := d * V d l
  have hK1 : 1 ≤ K := Nat.mul_pos hd (V_pos d l)
  have h1 : Filter.Tendsto (fun N : ℕ => (Nat.choose N n : ℝ) / (N : ℝ) ^ n)
      Filter.atTop (nhds (1 / (n.factorial : ℝ))) := tendsto_choose_div_pow n
  have h2 : Filter.Tendsto (fun N : ℕ => ((1 - β / (N : ℝ)) ^ N) ^ K)
      Filter.atTop (nhds ((Real.exp (-β)) ^ K)) :=
    (tendsto_one_sub_div_pow_exp β).pow K
  have h3 : Filter.Tendsto (fun N : ℕ => (1 - β / (N : ℝ)) ^ n)
      Filter.atTop (nhds (1 ^ n)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => β / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact (by simpa using tendsto_const_nhds.sub h0 :
      Filter.Tendsto (fun N : ℕ => 1 - β / (N : ℝ)) Filter.atTop (nhds 1)).pow n
  have h3inv : Filter.Tendsto (fun N : ℕ => ((1 - β / (N : ℝ)) ^ n)⁻¹)
      Filter.atTop (nhds 1) := by
    simpa using h3.inv₀ (by norm_num)
  have hcomb := (((h1.mul_const (β ^ n)).mul h2).mul h3inv).mul_const a_val
  have hlim_eq : 1 / (n.factorial : ℝ) * β ^ n * (Real.exp (-β)) ^ K * 1 * a_val =
      Real.exp (-(d : ℝ) * V d l * β) * (β ^ n / (n.factorial : ℝ) * a_val) := by
    rw [← Real.exp_nat_mul]
    have hex : (K : ℝ) * -β = -(d : ℝ) * V d l * β := by
      simp only [K, Nat.cast_mul]; ring
    rw [hex]
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max (Nat.ceil β + 1) (n + 1))] with N hN
  have hNgt : β < (N : ℝ) := by
    have : (Nat.ceil β : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    linarith [Nat.le_ceil β]
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt hβ hNgt
  have h1m_pos : 0 < 1 - β / (N : ℝ) := by
    have : β / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hNgt
    linarith
  have h1m_ne : (1 - β / (N : ℝ)) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt h1m_pos)
  have hnN : n ≤ N := by
    have := le_trans (le_max_right (Nat.ceil β + 1) (n + 1)) hN
    omega
  have hn_le_NK : n ≤ N * K := hnN.trans (Nat.le_mul_of_pos_right N hK1)
  rw [div_pow, ← pow_mul]
  have hsubpow : (1 - β / (N : ℝ)) ^ (N * K) * ((1 - β / (N : ℝ)) ^ n)⁻¹ =
      (1 - β / (N : ℝ)) ^ (N * K - n) := by
    rw [eq_comm, eq_mul_inv_iff_mul_eq₀ h1m_ne, ← pow_add, Nat.sub_add_cancel hn_le_NK]
  calc (Nat.choose N n : ℝ) / (N : ℝ) ^ n * β ^ n *
        (1 - β / (N : ℝ)) ^ (N * K) * ((1 - β / (N : ℝ)) ^ n)⁻¹ * a_val
      = (Nat.choose N n : ℝ) * (β ^ n / (N : ℝ) ^ n) *
        ((1 - β / (N : ℝ)) ^ (N * K) * ((1 - β / (N : ℝ)) ^ n)⁻¹) * a_val := by ring
    _ = (Nat.choose N n : ℝ) * (β ^ n / (N : ℝ) ^ n) *
        (1 - β / (N : ℝ)) ^ (N * K - n) * a_val := by rw [hsubpow]

private theorem discAvg_tail_le (K N R : ℕ) (β Mf : ℝ) (hβ : 0 ≤ β) (hMf : 0 ≤ Mf)
    (hp0 : 0 ≤ β / (N : ℝ)) (hp1 : β / (N : ℝ) ≤ 1)
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ Mf * (K : ℝ) ^ n) :
    |∑ n ∈ Finset.Ico R (N + 1),
        (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
          (1 - β / (N : ℝ)) ^ (N * K - n) * a n| ≤
      ∑' n : ℕ, Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) := by
  have hdom_sum : Summable (fun n : ℕ => Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((K : ℝ) * β)).mul_left Mf
  have hstep : |∑ n ∈ Finset.Ico R (N + 1),
      (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
        (1 - β / (N : ℝ)) ^ (N * K - n) * a n| ≤
      ∑ n ∈ Finset.range (N + 1 - R),
        Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) := by
    calc |∑ n ∈ Finset.Ico R (N + 1),
          (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
            (1 - β / (N : ℝ)) ^ (N * K - n) * a n|
        ≤ ∑ n ∈ Finset.Ico R (N + 1),
            |(Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
              (1 - β / (N : ℝ)) ^ (N * K - n) * a n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico R (N + 1),
            Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ)) := by
          apply Finset.sum_le_sum
          intro n _
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (pow_nonneg hp0 n),
            abs_of_nonneg (pow_nonneg (by linarith) _)]
          have h1p : (1 - β / (N : ℝ)) ^ (N * K - n) ≤ 1 :=
            pow_le_one₀ (by linarith) (by linarith)
          have hch : (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n ≤
              β ^ n / (n.factorial : ℝ) := by
            rw [div_pow]
            calc (Nat.choose N n : ℝ) * (β ^ n / (N : ℝ) ^ n)
                = ((Nat.choose N n : ℝ) / (N : ℝ) ^ n) * β ^ n := by ring
              _ ≤ (1 / (n.factorial : ℝ)) * β ^ n :=
                  mul_le_mul_of_nonneg_right (choose_div_pow_le N n) (pow_nonneg hβ n)
              _ = β ^ n / (n.factorial : ℝ) := by ring
          calc (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
                (1 - β / (N : ℝ)) ^ (N * K - n) * |a n|
              ≤ (β ^ n / (n.factorial : ℝ)) * 1 * (Mf * (K : ℝ) ^ n) := by
                apply mul_le_mul _ (ha n) (abs_nonneg _) (by positivity)
                exact mul_le_mul hch h1p (pow_nonneg (by linarith) _) (by positivity)
            _ = Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ)) := by
                rw [mul_pow]; ring
      _ = ∑ n ∈ Finset.range (N + 1 - R),
            Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) := by
          rw [Finset.sum_Ico_eq_sum_range]
          apply Finset.sum_congr rfl
          intro k _
          rw [Nat.add_comm]
  exact hstep.trans (Summable.sum_le_tsum (Finset.range (N + 1 - R))
    (fun _ _ => by positivity) ((summable_nat_add_iff R).mpr hdom_sum))

private theorem avg_tail_le (d l R : ℕ) (β Mf : ℝ) (hβ : 0 ≤ β) (hMf : 0 ≤ Mf)
    (f : Equiv.Perm (X d l) → ℝ)
    (ha : ∀ n, |∑ e : Fin n → E d l, f (net d l n e)| ≤ Mf * ((d * V d l : ℕ) : ℝ) ^ n) :
    |∑' n : ℕ, Real.exp (-(d : ℝ) * V d l * β) *
        (β ^ (n + R) / ((n + R).factorial : ℝ) * ∑ e : Fin (n + R) → E d l, f (net d l (n + R) e))| ≤
      ∑' n : ℕ, Mf * ((((d * V d l : ℕ) : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) := by
  let K : ℕ := d * V d l
  have hdom_sum : Summable (fun n : ℕ => Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((K : ℝ) * β)).mul_left Mf
  have hexp_le : Real.exp (-(d : ℝ) * V d l * β) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (d : ℝ) * V d l * β := by positivity
    linarith
  have hs_tail : Summable (fun n : ℕ =>
      Real.exp (-(d : ℝ) * V d l * β) *
        (β ^ (n + R) / ((n + R).factorial : ℝ) *
          ∑ e : Fin (n + R) → E d l, f (net d l (n + R) e))) :=
    (summable_nat_add_iff R).mpr ((summable_avg_term d l β f).mul_left _)
  have hterm_le : ∀ n : ℕ,
      ‖Real.exp (-(d : ℝ) * V d l * β) *
        (β ^ (n + R) / ((n + R).factorial : ℝ) *
          ∑ e : Fin (n + R) → E d l, f (net d l (n + R) e))‖ ≤
      Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ β ^ (n + R) / ((n + R).factorial : ℝ))]
    calc Real.exp (-(d : ℝ) * V d l * β) *
          (β ^ (n + R) / ((n + R).factorial : ℝ) *
            |∑ e : Fin (n + R) → E d l, f (net d l (n + R) e)|)
        ≤ 1 * (β ^ (n + R) / ((n + R).factorial : ℝ) * (Mf * (K : ℝ) ^ (n + R))) := by
          apply mul_le_mul hexp_le _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_left (ha (n + R)) (by positivity)
      _ = Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) := by
          rw [mul_pow]; ring
  calc |∑' n : ℕ, Real.exp (-(d : ℝ) * V d l * β) *
        (β ^ (n + R) / ((n + R).factorial : ℝ) *
          ∑ e : Fin (n + R) → E d l, f (net d l (n + R) e))|
      = ‖∑' n : ℕ, Real.exp (-(d : ℝ) * V d l * β) *
        (β ^ (n + R) / ((n + R).factorial : ℝ) *
          ∑ e : Fin (n + R) → E d l, f (net d l (n + R) e))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖Real.exp (-(d : ℝ) * V d l * β) *
        (β ^ (n + R) / ((n + R).factorial : ℝ) *
          ∑ e : Fin (n + R) → E d l, f (net d l (n + R) e))‖ :=
      norm_tsum_le_tsum_norm hs_tail.norm
    _ ≤ ∑' n : ℕ, Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) :=
      Summable.tsum_le_tsum hterm_le hs_tail.norm ((summable_nat_add_iff R).mpr hdom_sum)

theorem tendsto_discAvg_avg (d l : ℕ) (β : ℝ) (hβ : 0 ≤ β) (f : Equiv.Perm (X d l) → ℝ) :
    Filter.Tendsto (fun N : ℕ => discAvg d l N β f) Filter.atTop (nhds (avg d l β f)) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have heq : ∀ N : ℕ, discAvg 0 l N β f = avg 0 l β f := by
      intro N
      have hdisc : discAvg 0 l N β f = f 1 := by
        unfold discAvg
        have hperm : ∀ ω : SwitchCfg 0 l N, permOf 0 l N ω = 1 := by
          intro ω; unfold permOf slicePerm; simp
        simp_rw [hperm, ← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]
      have havg : avg 0 l β f = f 1 := by
        unfold avg
        simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
        rw [tsum_eq_single 0]
        · have huniv : ∀ e : Fin 0 → E 0 l, net 0 l 0 e = 1 := fun e => by simp [net]
          simp [huniv]
        · intro n hn
          have hemp : IsEmpty (Fin n → E 0 l) := ⟨fun e => Fin.elim0 (e ⟨0, Nat.pos_of_ne_zero hn⟩).2⟩
          simp [Finset.univ_eq_empty]
      rw [hdisc, havg]
    simp_rw [heq]
    exact tendsto_const_nhds
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let K : ℕ := d * V d l
    let Mf : ℝ := ∑ σ : Equiv.Perm (X d l), |f σ|
    have hMf_nn : 0 ≤ Mf := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hf_le : ∀ σ : Equiv.Perm (X d l), |f σ| ≤ Mf := fun σ =>
      Finset.single_le_sum (f := fun τ => |f τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
    let a : ℕ → ℝ := fun n => ∑ e : Fin n → E d l, f (net d l n e)
    have ha_le : ∀ n : ℕ, |a n| ≤ Mf * (K : ℝ) ^ n := by
      intro n
      calc |a n| ≤ ∑ e : Fin n → E d l, |f (net d l n e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Fin n → E d l, Mf := Finset.sum_le_sum (fun e _ => hf_le _)
        _ = Mf * (K : ℝ) ^ n := by
            simp [Finset.sum_const, Fintype.card_fin, K, nsmul_eq_mul, mul_comm]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdom_sum : Summable (fun n : ℕ => Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ((K : ℝ) * β)).mul_left Mf
    have htail_tend : Filter.Tendsto
        (fun R : ℕ => ∑' n : ℕ, Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      have hps := hdom_sum.hasSum.tendsto_sum_nat
      have hconst : Filter.Tendsto
          (fun _ : ℕ => ∑' n : ℕ, Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ)))
          Filter.atTop (nhds (∑' n : ℕ, Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ)))) :=
        tendsto_const_nhds
      have hsub : Filter.Tendsto
          (fun R : ℕ => (∑' n : ℕ, Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ))) -
            ∑ n ∈ Finset.range R, Mf * (((K : ℝ) * β) ^ n / (n.factorial : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using hconst.sub hps
      refine hsub.congr (fun R => ?_)
      have heq := Summable.sum_add_tsum_nat_add R hdom_sum
      linarith
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp htail_tend (ε / 4) (by linarith)
    have hR_tail : ∑' n : ℕ, Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) < ε / 4 := by
      have hnn : 0 ≤ ∑' n : ℕ, Mf * (((K : ℝ) * β) ^ (n + R) / ((n + R).factorial : ℝ)) :=
        tsum_nonneg (fun n => by positivity)
      have h := hR R le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      exact h
    have hfin_lim : ∀ m : ℕ, Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range m,
          (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
            (1 - β / (N : ℝ)) ^ (N * K - n) * a n)
        Filter.atTop
        (nhds (∑ n ∈ Finset.range m,
          Real.exp (-(d : ℝ) * V d l * β) * (β ^ n / (n.factorial : ℝ) * a n))) := by
      intro m
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact tendsto_const_nhds
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (discAvg_coeff_tendsto d l hd_pos β hβ (a k) k)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hfin_lim R) (ε / 4) (by linarith)
    have hbad_lim : Filter.Tendsto (fun N : ℕ => Mf * (K : ℝ) ^ 2 * β ^ 2 / (N : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hbad_lim (ε / 4) (by linarith)
    refine ⟨max (max N₁ N₂) (max R (Nat.ceil β + 1)), fun N hN => ?_⟩
    have hN_ge_N₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN_ge_N₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN_ge_R : R ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_ge_β : Nat.ceil β + 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hNgt : β < (N : ℝ) := by
      have : (Nat.ceil β : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ge_β
      linarith [Nat.le_ceil β]
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt hβ hNgt
    have hp0 : 0 ≤ β / (N : ℝ) := div_nonneg hβ (le_of_lt hNpos)
    have hp1 : β / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (le_of_lt hNgt)
    have h1_lt : |(∑ n ∈ Finset.range R,
          (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
            (1 - β / (N : ℝ)) ^ (N * K - n) * a n) -
        (∑ n ∈ Finset.range R,
          Real.exp (-(d : ℝ) * V d l * β) * (β ^ n / (n.factorial : ℝ) * a n))| < ε / 4 := by
      simpa [Real.dist_eq] using hN₁ N hN_ge_N₁
    have h2_lt : |∑ ω ∈ Finset.univ.filter (fun ω => ¬ isGoodCfg d l N ω),
        bernWeight d l N (β / (N : ℝ)) ω * f (permOf d l N ω)| < ε / 4 := by
      have hle : |∑ ω ∈ Finset.univ.filter (fun ω => ¬ isGoodCfg d l N ω),
          bernWeight d l N (β / (N : ℝ)) ω * f (permOf d l N ω)| ≤
          Mf * (K : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by
        calc |∑ ω ∈ Finset.univ.filter (fun ω => ¬ isGoodCfg d l N ω),
              bernWeight d l N (β / (N : ℝ)) ω * f (permOf d l N ω)|
            ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ isGoodCfg d l N ω),
                |bernWeight d l N (β / (N : ℝ)) ω * f (permOf d l N ω)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ isGoodCfg d l N ω),
                bernWeight d l N (β / (N : ℝ)) ω * Mf := by
              apply Finset.sum_le_sum; intro ω _
              rw [abs_mul, abs_of_nonneg (bernWeight_nonneg d l N _ hp0 hp1 ω)]
              exact mul_le_mul_of_nonneg_left (hf_le _) (bernWeight_nonneg d l N _ hp0 hp1 ω)
          _ = (∑ ω ∈ Finset.univ.filter (fun ω => ¬ isGoodCfg d l N ω),
                bernWeight d l N (β / (N : ℝ)) ω) * Mf := (Finset.sum_mul _ _ _).symm
          _ ≤ ((N : ℝ) * (K : ℝ) ^ 2 * (β / (N : ℝ)) ^ 2) * Mf :=
              mul_le_mul_of_nonneg_right (sum_bad_bernWeight_le d l N _ hp0 hp1) hMf_nn
          _ = Mf * (K : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by
              rw [div_pow]; field_simp [ne_of_gt hNpos]
      have hlt : Mf * (K : ℝ) ^ 2 * β ^ 2 / (N : ℝ) < ε / 4 := by
        have h := hN₂ N hN_ge_N₂
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      linarith
    have h3_lt : |∑ n ∈ Finset.Ico R (N + 1),
        (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
          (1 - β / (N : ℝ)) ^ (N * K - n) * a n| < ε / 4 :=
      lt_of_le_of_lt (discAvg_tail_le K N R β Mf hβ hMf_nn hp0 hp1 a ha_le) hR_tail
    have h4_lt : |∑' n : ℕ, Real.exp (-(d : ℝ) * V d l * β) *
        (β ^ (n + R) / ((n + R).factorial : ℝ) * a (n + R))| < ε / 4 :=
      lt_of_le_of_lt (avg_tail_le d l R β Mf hβ hMf_nn f ha_le) hR_tail
    have hdecomp_disc : discAvg d l N β f =
        (∑ n ∈ Finset.range R,
          (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n * (1 - β / (N : ℝ)) ^ (N * K - n) * a n) +
        (∑ n ∈ Finset.Ico R (N + 1),
          (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n * (1 - β / (N : ℝ)) ^ (N * K - n) * a n) +
        (∑ ω ∈ Finset.univ.filter (fun ω => ¬ isGoodCfg d l N ω),
          bernWeight d l N (β / (N : ℝ)) ω * f (permOf d l N ω)) := by
      unfold discAvg
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (isGoodCfg d l N)]
      rw [sum_good_discAvg]
      rw [← Finset.sum_range_add_sum_Ico
        (f := fun n => (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n *
          (1 - β / (N : ℝ)) ^ (N * K - n) * a n) (by omega : R ≤ N + 1)]
    have hdecomp_avg : avg d l β f =
        (∑ n ∈ Finset.range R,
          Real.exp (-(d : ℝ) * V d l * β) * (β ^ n / (n.factorial : ℝ) * a n)) +
        (∑' n : ℕ, Real.exp (-(d : ℝ) * V d l * β) *
          (β ^ (n + R) / ((n + R).factorial : ℝ) * a (n + R))) := by
      unfold avg
      rw [← tsum_mul_left]
      exact (Summable.sum_add_tsum_nat_add R ((summable_avg_term d l β f).mul_left _)).symm
    rw [Real.dist_eq, hdecomp_disc, hdecomp_avg]
    set A1 := ∑ n ∈ Finset.range R,
      (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n * (1 - β / (N : ℝ)) ^ (N * K - n) * a n
    set A2 := ∑ n ∈ Finset.Ico R (N + 1),
      (Nat.choose N n : ℝ) * (β / (N : ℝ)) ^ n * (1 - β / (N : ℝ)) ^ (N * K - n) * a n
    set B1 := ∑ ω ∈ Finset.univ.filter (fun ω => ¬ isGoodCfg d l N ω),
      bernWeight d l N (β / (N : ℝ)) ω * f (permOf d l N ω)
    set C1 := ∑ n ∈ Finset.range R,
      Real.exp (-(d : ℝ) * V d l * β) * (β ^ n / (n.factorial : ℝ) * a n)
    set C2 := ∑' n : ℕ, Real.exp (-(d : ℝ) * V d l * β) *
      (β ^ (n + R) / ((n + R).factorial : ℝ) * a (n + R))
    have htri : |(A1 + A2 + B1) - (C1 + C2)| ≤ |A1 - C1| + |A2| + |B1| + |C2| := by
      have heq : (A1 + A2 + B1) - (C1 + C2) = (A1 - C1) + A2 + B1 + (-C2) := by ring
      rw [heq]
      calc |(A1 - C1) + A2 + B1 + -C2|
          ≤ |(A1 - C1) + A2 + B1| + |-C2| := abs_add_le _ _
        _ ≤ |(A1 - C1) + A2| + |B1| + |C2| := by rw [abs_neg]; linarith [abs_add_le ((A1 - C1) + A2) B1]
        _ ≤ |A1 - C1| + |A2| + |B1| + |C2| := by linarith [abs_add_le (A1 - C1) A2]
    linarith

theorem avg_le_of_eventually_discAvg_le (d l : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (f : Equiv.Perm (X d l) → ℝ) (B : ℝ)
    (h : ∀ᶠ N : ℕ in Filter.atTop, discAvg d l N β f ≤ B) :
    avg d l β f ≤ B :=
  le_of_tendsto (tendsto_discAvg_avg d l β hβ f) h

end Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
