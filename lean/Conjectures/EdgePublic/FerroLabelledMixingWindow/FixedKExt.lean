import Conjectures.EdgePublic.FerroLabelledMixingWindow.BkSpaceGap

namespace FerroPermCmp

open Finset BigOperators

section GridExtensionAndRouting

def zmodDist (n : ℕ) (a b : ZMod n) : ℕ :=
  min (b - a).val (a - b).val

lemma zmodDist_self (n : ℕ) (a : ZMod n) : zmodDist n a a = 0 := by
  simp [zmodDist]

lemma zmodDist_comm (n : ℕ) (a b : ZMod n) : zmodDist n a b = zmodDist n b a := by
  simp [zmodDist, min_comm]

lemma zmodDist_eq_zero_iff (n : ℕ) [NeZero n] (a b : ZMod n) :
    zmodDist n a b = 0 ↔ a = b := by
  simp only [zmodDist, Nat.min_eq_zero_iff, ZMod.val_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.elim Eq.symm id, fun h => Or.inr h⟩

lemma zmod_val_neg {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    (-a).val = n - a.val := by
  have h0 : (a + (-a)).val = 0 := by simp
  rw [ZMod.val_add] at h0
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
  have hna_pos : 0 < (-a).val := Nat.pos_of_ne_zero fun h =>
    ha (neg_eq_zero.mp ((ZMod.val_eq_zero (-a)).mp h))
  have ha_lt : a.val < n := a.val_lt
  have hna_lt : (-a).val < n := (-a).val_lt
  have hdiv : n ∣ a.val + (-a).val := Nat.dvd_of_mod_eq_zero h0
  obtain ⟨q, hq⟩ := hdiv
  have hq1 : q = 1 := by nlinarith
  rw [hq1, mul_one] at hq
  omega

lemma zmodDist_triangle (n : ℕ) [NeZero n] (a b c : ZMod n) :
    zmodDist n a c ≤ zmodDist n a b + zmodDist n b c := by
  have hle_val : ∀ x y : ZMod n, (x + y).val ≤ x.val + y.val := fun x y => by
    rw [ZMod.val_add]; exact Nat.mod_le _ _
  have h1 : (c - a).val ≤ (c - b).val + (b - a).val := by
    have : c - a = (c - b) + (b - a) := by ring
    rw [this]; exact hle_val _ _
  have h2 : (a - c).val ≤ (a - b).val + (b - c).val := by
    have : a - c = (a - b) + (b - c) := by ring
    rw [this]; exact hle_val _ _
  have h3 : min (c - a).val (a - c).val ≤ (b - a).val + (b - c).val := by
    by_cases hbc : b - c = 0
    · have : b = c := sub_eq_zero.mp hbc
      subst this; simp
    · by_cases hba : b - a = 0
      · have : b = a := sub_eq_zero.mp hba
        subst this; simp
      · by_cases hle : (b - c).val ≤ (b - a).val
        · have hsub' : c - a = (b - a) - (b - c) := by ring
          have hval : (c - a).val = (b - a).val - (b - c).val := by
            rw [hsub']
            have hlt : (b - a).val - (b - c).val < n := by have := (b - a).val_lt; omega
            have hcast : (((b - a).val - (b - c).val : ℕ) : ZMod n) = (b - a) - (b - c) := by
              rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          have : min (c - a).val (a - c).val ≤ (c - a).val := min_le_left _ _
          omega
        · have hlt' : (b - a).val ≤ (b - c).val := by omega
          have hsub : a - c = (b - c) - (b - a) := by ring
          have hval : (a - c).val = (b - c).val - (b - a).val := by
            rw [hsub]
            have hlt : (b - c).val - (b - a).val < n := by have := (b - c).val_lt; omega
            have hcast : (((b - c).val - (b - a).val : ℕ) : ZMod n) = (b - c) - (b - a) := by
              rw [Nat.cast_sub hlt', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          have : min (c - a).val (a - c).val ≤ (a - c).val := min_le_right _ _
          omega
  have h4 : min (c - a).val (a - c).val ≤ (a - b).val + (c - b).val := by
    by_cases hcb : c - b = 0
    · have : c = b := sub_eq_zero.mp hcb
      subst this; simp
    · by_cases hab : a - b = 0
      · have : a = b := sub_eq_zero.mp hab
        subst this; simp
      · by_cases hle : (a - b).val ≤ (c - b).val
        · have hsub : c - a = (c - b) - (a - b) := by ring
          have hval : (c - a).val = (c - b).val - (a - b).val := by
            rw [hsub]
            have hlt : (c - b).val - (a - b).val < n := by have := (c - b).val_lt; omega
            have hcast : (((c - b).val - (a - b).val : ℕ) : ZMod n) = (c - b) - (a - b) := by
              rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          have : min (c - a).val (a - c).val ≤ (c - a).val := min_le_left _ _
          omega
        · have hlt' : (c - b).val ≤ (a - b).val := by omega
          have hsub : a - c = (a - b) - (c - b) := by ring
          have hval : (a - c).val = (a - b).val - (c - b).val := by
            rw [hsub]
            have hlt : (a - b).val - (c - b).val < n := by have := (a - b).val_lt; omega
            have hcast : (((a - b).val - (c - b).val : ℕ) : ZMod n) = (a - b) - (c - b) := by
              rw [Nat.cast_sub hlt', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast_of_lt hlt]
          have : min (c - a).val (a - c).val ≤ (a - c).val := min_le_right _ _
          omega
  unfold zmodDist
  omega

def torusDist (l : ℕ) (u v : Torus l) : ℕ :=
  ∑ d : Fin 3, zmodDist (l + 3) (u d) (v d)

lemma torusDist_self (l : ℕ) (u : Torus l) : torusDist l u u = 0 := by
  simp [torusDist, zmodDist_self]

lemma torusDist_comm (l : ℕ) (u v : Torus l) : torusDist l u v = torusDist l v u := by
  simp only [torusDist, zmodDist_comm]

lemma torusDist_eq_zero_iff (l : ℕ) (u v : Torus l) : torusDist l u v = 0 ↔ u = v := by
  simp only [torusDist, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    zmodDist_eq_zero_iff]
  exact ⟨fun h => funext h, fun h d => congr_fun h d⟩

lemma torusDist_triangle (l : ℕ) (u v w : Torus l) :
    torusDist l u w ≤ torusDist l u v + torusDist l v w := by
  unfold torusDist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => zmodDist_triangle (l + 3) (u d) (v d) (w d)

lemma torusDist_edgeTip (l : ℕ) (u : Torus l) (d : Fin 3) :
    torusDist l u (edgeTip u d) = 1 := by
  unfold torusDist
  rw [Finset.sum_eq_single d]
  · simp only [edgeTip, ite_true, zmodDist]
    have h1 : (u d + 1 - u d : ZMod (l + 3)) = 1 := by ring
    have h2 : (u d - (u d + 1) : ZMod (l + 3)) = -1 := by ring
    rw [h1, h2]
    have hv1 : (1 : ZMod (l + 3)).val = 1 := ZMod.val_one'' (by omega)
    have hvm : (-1 : ZMod (l + 3)).val = l + 2 := by
      have h1ne : (1 : ZMod (l + 3)) ≠ 0 := fun h => by
        have := congr_arg ZMod.val h; rw [hv1, ZMod.val_zero] at this; omega
      rw [zmod_val_neg h1ne, hv1]; omega
    rw [hv1, hvm]; omega
  · intro d' _ hne; simp [edgeTip, hne, zmodDist_self]
  · intro h; exact absurd (Finset.mem_univ d) h

lemma edgeTip_ne_self (l : ℕ) (u : Torus l) (d : Fin 3) : edgeTip u d ≠ u := by
  intro h
  have := torusDist_edgeTip l u d
  rw [h, torusDist_self] at this; omega

lemma card_torusBall_le (l R : ℕ) (v : Torus l) :
    (Finset.univ.filter fun u : Torus l => torusDist l u v ≤ R).card ≤ (2 * R + 1) ^ 3 := by
  let S1 : Finset (ZMod (l + 3)) :=
    (Finset.range (2 * R + 1)).image fun m : ℕ => (((m : ℤ) - (R : ℤ) : ℤ) : ZMod (l + 3))
  have hS1_card : S1.card ≤ 2 * R + 1 := Finset.card_image_le.trans (by simp)
  let B := Finset.univ.filter fun u : Torus l => torusDist l u v ≤ R
  have hmem : ∀ u ∈ B, ∀ d : Fin 3, u d - v d ∈ S1 := by
    intro u hu d
    have hdist : zmodDist (l + 3) (u d) (v d) ≤ R :=
      (Finset.single_le_sum (f := fun i : Fin 3 => zmodDist (l + 3) (u i) (v i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)).trans (Finset.mem_filter.mp hu).2
    unfold zmodDist at hdist
    rcases le_total (v d - u d).val (u d - v d).val with hle | hle
    · rw [min_eq_left hle] at hdist
      refine Finset.mem_image.mpr ⟨R - (v d - u d).val, Finset.mem_range.mpr (by omega), ?_⟩
      have hcast : (((R - (v d - u d).val : ℕ) : ℤ) - (R : ℤ)) = -((v d - u d).val : ℤ) := by omega
      rw [hcast, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · rw [min_eq_right hle] at hdist
      refine Finset.mem_image.mpr ⟨R + (u d - v d).val, Finset.mem_range.mpr (by omega), ?_⟩
      have hcast : (((R + (u d - v d).val : ℕ) : ℤ) - (R : ℤ)) = ((u d - v d).val : ℤ) := by omega
      rw [hcast, Int.cast_natCast, ZMod.natCast_zmod_val]
  let f : Torus l → Fin 3 → ZMod (l + 3) := fun u d => u d - v d
  have hfinj : Function.Injective f := fun u₁ u₂ h => funext fun d => by
    have := congr_fun h d; dsimp [f] at this; exact sub_left_inj.mp this
  have hsub : B.image f ⊆ Fintype.piFinset fun _ : Fin 3 => S1 := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact Fintype.mem_piFinset.mpr fun d => hmem u hu d
  calc B.card = (B.image f).card := (Finset.card_image_of_injective B hfinj).symm
    _ ≤ (Fintype.piFinset fun _ : Fin 3 => S1).card := Finset.card_le_card hsub
    _ = S1.card ^ 3 := by simp [Fintype.card_piFinset]
    _ ≤ (2 * R + 1) ^ 3 := Nat.pow_le_pow_left hS1_card 3

private lemma exists_step_closer (l : ℕ) {u v : Torus l} (hne : u ≠ v) :
    ∃ e : Torus l × Fin 3,
      let τ := Equiv.swap e.1 (edgeTip e.1 e.2)
      (e.1 = u ∨ edgeTip e.1 e.2 = u) ∧
      torusDist l (τ u) v + 1 = torusDist l u v := by
  have hex_d : ∃ d : Fin 3, u d ≠ v d := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨d, hd⟩ := hex_d
  have hpos : 0 < zmodDist (l + 3) (u d) (v d) :=
    Nat.pos_of_ne_zero fun h0 => hd ((zmodDist_eq_zero_iff (l + 3) (u d) (v d)).mp h0)
  by_cases hdir : (v d - u d).val ≤ (u d - v d).val
  · refine ⟨(u, d), Or.inl rfl, ?_⟩
    dsimp only
    rw [Equiv.swap_apply_left]
    have hzd : zmodDist (l + 3) (edgeTip u d d) (v d) + 1 = zmodDist (l + 3) (u d) (v d) := by
      simp only [edgeTip, ite_true, zmodDist]
      rw [min_eq_left hdir]
      have hne_vu : v d - u d ≠ 0 := sub_ne_zero.mpr hd.symm
      have hv_pos : 0 < (v d - u d).val := Nat.pos_of_ne_zero fun h => hne_vu ((ZMod.val_eq_zero _).mp h)
      have hdiff1 : (v d - (u d + 1)).val = (v d - u d).val - 1 := by
        have hlt : (v d - u d).val - 1 < l + 3 := by have := (v d - u d).val_lt; omega
        have hc : (((v d - u d).val - 1 : ℕ) : ZMod (l + 3)) = v d - (u d + 1) := by
          rw [Nat.cast_sub hv_pos, ZMod.natCast_zmod_val, Nat.cast_one]; ring
        rw [← hc, ZMod.val_natCast_of_lt hlt]
      have hle2 : (v d - (u d + 1)).val ≤ (u d + 1 - v d).val := by
        by_cases h0 : v d - (u d + 1) = 0
        · rw [h0, ZMod.val_zero]; exact Nat.zero_le _
        · have hneg1 := zmod_val_neg h0
          have hneg2 : -(v d - (u d + 1)) = u d + 1 - v d := by ring
          rw [hneg2] at hneg1
          have hneg3 := zmod_val_neg hne_vu
          have hneg4 : -(v d - u d) = u d - v d := by ring
          rw [hneg4] at hneg3
          omega
      rw [min_eq_left hle2, hdiff1]; omega
    unfold torusDist
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
    have hrest : ∑ d' ∈ Finset.univ.erase d, zmodDist (l + 3) (edgeTip u d d') (v d') =
        ∑ d' ∈ Finset.univ.erase d, zmodDist (l + 3) (u d') (v d') := by
      apply Finset.sum_congr rfl; intro d' hd'
      simp [edgeTip, (Finset.mem_erase.mp hd').1]
    rw [hrest]; omega
  · let u' : Torus l := fun i => if i = d then u d - 1 else u i
    have htip : edgeTip u' d = u := by
      funext i; simp only [edgeTip, u']
      by_cases hi : i = d
      · subst hi; simp
      · simp [hi]
    refine ⟨(u', d), Or.inr htip, ?_⟩
    dsimp only
    rw [htip, Equiv.swap_apply_right]
    have hdir' : (u d - v d).val ≤ (v d - u d).val := by omega
    have hzd : zmodDist (l + 3) (u' d) (v d) + 1 = zmodDist (l + 3) (u d) (v d) := by
      simp only [u', ite_true, zmodDist]
      rw [min_eq_right hdir']
      have hne_uv : u d - v d ≠ 0 := sub_ne_zero.mpr hd
      have hv_pos : 0 < (u d - v d).val := Nat.pos_of_ne_zero fun h => hne_uv ((ZMod.val_eq_zero _).mp h)
      have hdiff1 : (u d - 1 - v d).val = (u d - v d).val - 1 := by
        have hlt : (u d - v d).val - 1 < l + 3 := by have := (u d - v d).val_lt; omega
        have hc : (((u d - v d).val - 1 : ℕ) : ZMod (l + 3)) = u d - 1 - v d := by
          rw [Nat.cast_sub hv_pos, ZMod.natCast_zmod_val, Nat.cast_one]; ring
        rw [← hc, ZMod.val_natCast_of_lt hlt]
      have hle2 : (u d - 1 - v d).val ≤ (v d - (u d - 1)).val := by
        by_cases h0 : u d - 1 - v d = 0
        · rw [h0, ZMod.val_zero]; exact Nat.zero_le _
        · have hneg1 := zmod_val_neg h0
          have hneg2 : -(u d - 1 - v d) = v d - (u d - 1) := by ring
          rw [hneg2] at hneg1
          have hneg3 := zmod_val_neg hne_uv
          have hneg4 : -(u d - v d) = v d - u d := by ring
          rw [hneg4] at hneg3
          omega
      rw [min_eq_right hle2, hdiff1]; omega
    unfold torusDist
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
    have hrest : ∑ d' ∈ Finset.univ.erase d, zmodDist (l + 3) (u' d') (v d') =
        ∑ d' ∈ Finset.univ.erase d, zmodDist (l + 3) (u d') (v d') := by
      apply Finset.sum_congr rfl; intro d' hd'
      simp [u', (Finset.mem_erase.mp hd').1]
    rw [hrest]; omega

def edgeSwapPerm (l : ℕ) (e : Torus l × Fin 3) : Equiv.Perm (Torus l) :=
  Equiv.swap e.1 (edgeTip e.1 e.2)

def edgeListPerm (l : ℕ) (L : List (Torus l × Fin 3)) : Equiv.Perm (Torus l) :=
  L.foldl (fun acc e => edgeSwapPerm l e * acc) 1

lemma edgeListPerm_nil (l : ℕ) : edgeListPerm l [] = 1 := rfl

lemma edgeListPerm_append (l : ℕ) (L₁ L₂ : List (Torus l × Fin 3)) :
    edgeListPerm l (L₁ ++ L₂) = edgeListPerm l L₂ * edgeListPerm l L₁ := by
  have hgen : ∀ (L : List (Torus l × Fin 3)) (acc : Equiv.Perm (Torus l)),
      L.foldl (fun a e => edgeSwapPerm l e * a) acc = edgeListPerm l L * acc := by
    intro L
    induction L with
    | nil => intro acc; simp [edgeListPerm]
    | cons e rest ih =>
      intro acc
      have h1 := ih (edgeSwapPerm l e * acc)
      have h2 := ih (edgeSwapPerm l e * 1)
      change rest.foldl (fun a e => edgeSwapPerm l e * a) (edgeSwapPerm l e * acc) =
        rest.foldl (fun a e => edgeSwapPerm l e * a) (edgeSwapPerm l e * 1) * acc
      rw [h1, h2, mul_one, mul_assoc]
  unfold edgeListPerm
  rw [List.foldl_append, hgen]
  rfl

lemma edgeListPerm_singleton (l : ℕ) (e : Torus l × Fin 3) :
    edgeListPerm l [e] = edgeSwapPerm l e := by
  simp [edgeListPerm]

private lemma exists_swapEdges_aux (l : ℕ) :
    ∀ D : ℕ, ∀ u v : Torus l, torusDist l u v = D →
      ∃ L : List (Torus l × Fin 3),
        edgeListPerm l L = Equiv.swap u v ∧
        L.length ≤ 2 * D ∧
        ∀ e ∈ L, torusDist l e.1 u ≤ D ∧ torusDist l (edgeTip e.1 e.2) u ≤ D := by
  intro D
  induction D with
  | zero =>
    intro u v hD
    have heq : u = v := (torusDist_eq_zero_iff l u v).mp hD
    subst heq
    exact ⟨[], by rw [edgeListPerm_nil, Equiv.swap_self]; rfl, by simp, by simp⟩
  | succ D ih =>
    intro u v hD
    have hne : u ≠ v := fun h => by rw [h, torusDist_self] at hD; omega
    obtain ⟨e, he_u, hstep⟩ := exists_step_closer l hne
    let τ := edgeSwapPerm l e
    let u' := τ u
    have hu'_dist : torusDist l u' v = D := by dsimp [u', τ, edgeSwapPerm]; omega
    have hu'_u : torusDist l u' u = 1 := by
      rcases he_u with h1 | h1
      · have : u' = edgeTip u e.2 := by dsimp [u', τ, edgeSwapPerm]; rw [h1, Equiv.swap_apply_left]
        rw [this, torusDist_comm]; exact torusDist_edgeTip l u e.2
      · have : u' = e.1 := by dsimp [u', τ, edgeSwapPerm]; rw [← h1, Equiv.swap_apply_right]
        rw [this, ← h1]; exact torusDist_edgeTip l e.1 e.2
    have he_bd : torusDist l e.1 u ≤ D + 1 ∧ torusDist l (edgeTip e.1 e.2) u ≤ D + 1 := by
      rcases he_u with h1 | h1
      · rw [h1, torusDist_self, torusDist_comm, torusDist_edgeTip]; exact ⟨Nat.zero_le _, by omega⟩
      · rw [h1, torusDist_self, ← h1, torusDist_edgeTip]; exact ⟨by omega, Nat.zero_le _⟩
    by_cases hD0 : D = 0
    · subst hD0
      have hu'_v : u' = v := (torusDist_eq_zero_iff l u' v).mp hu'_dist
      have hτ_eq : τ = Equiv.swap u v := by
        rcases he_u with h1 | h1
        · have h2 : edgeTip u e.2 = v := by
            have hu'e : Equiv.swap e.1 (edgeTip e.1 e.2) u = v := hu'_v
            rw [h1] at hu'e
            rwa [Equiv.swap_apply_left] at hu'e
          dsimp only [τ, edgeSwapPerm]
          rw [h1, h2]
        · have h2 : e.1 = v := by
            have hu'e : Equiv.swap e.1 (edgeTip e.1 e.2) u = v := hu'_v
            rw [h1] at hu'e
            rwa [Equiv.swap_apply_right] at hu'e
          dsimp only [τ, edgeSwapPerm]
          rw [h1, h2, Equiv.swap_comm]
      refine ⟨[e], ?_, by simp, fun e' he' => by
        simp only [List.mem_singleton] at he'; subst he'; exact he_bd⟩
      rw [edgeListPerm_singleton]; exact hτ_eq
    · obtain ⟨L', hL'_perm, hL'_len, hL'_bd⟩ := ih u' v hu'_dist
      refine ⟨[e] ++ L' ++ [e], ?_, ?_, ?_⟩
      · rw [edgeListPerm_append, edgeListPerm_append, edgeListPerm_singleton, hL'_perm]
        have hτv : τ v = v := by
          have hv1 : v ≠ e.1 := by
            intro h
            rcases he_u with h1 | h1
            · rw [h, h1] at hne; exact hne rfl
            · have : u' = v := by
                dsimp [u', τ, edgeSwapPerm]; rw [← h1, Equiv.swap_apply_right, h]
              rw [this, torusDist_self] at hu'_dist; omega
          have hv2 : v ≠ edgeTip e.1 e.2 := by
            intro h
            rcases he_u with h1 | h1
            · have : u' = v := by
                dsimp [u', τ, edgeSwapPerm]; rw [h1, Equiv.swap_apply_left, ← h1, h]
              rw [this, torusDist_self] at hu'_dist; omega
            · rw [h, h1] at hne; exact hne rfl
          exact Equiv.swap_apply_of_ne_of_ne hv1 hv2
        have hτu' : τ u' = u := by
          dsimp [u', τ, edgeSwapPerm]; exact Equiv.swap_apply_self _ _ _
        refine Equiv.ext fun x => ?_
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hτ2 : τ (τ x) = x := Equiv.swap_apply_self _ _ _
        have h1 : τ (Equiv.swap u' v (τ x)) = Equiv.swap (τ u') (τ v) x := by
          by_cases hx1 : τ x = u'
          · have hx : x = u := by rw [← hτ2, hx1, hτu']
            rw [hx1, Equiv.swap_apply_left, hx, hτu', Equiv.swap_apply_left]
          · by_cases hx2 : τ x = v
            · have hx : x = v := by rw [← hτ2, hx2, hτv]
              rw [hx2, Equiv.swap_apply_right, hx, hτv, Equiv.swap_apply_right]
            · have hx1' : x ≠ τ u' := fun h => hx1 (by rw [h]; exact Equiv.swap_apply_self _ _ _)
              have hx2' : x ≠ τ v := fun h => hx2 (by rw [h]; exact Equiv.swap_apply_self _ _ _)
              rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, hτ2, Equiv.swap_apply_of_ne_of_ne hx1' hx2']
        rw [h1, hτu', hτv]
      · simp only [List.length_append, List.length_singleton]; omega
      · intro e' he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with (rfl | hmem) | rfl
        · exact he_bd
        · have ⟨h1, h2⟩ := hL'_bd e' hmem
          exact ⟨(torusDist_triangle l e'.1 u' u).trans (by omega),
                 (torusDist_triangle l (edgeTip e'.1 e'.2) u' u).trans (by omega)⟩
        · exact he_bd

lemma edgeListPerm_move_bound (l : ℕ) {L : List (Torus l × Fin 3)} {u : Torus l} {D : ℕ}
    (hL : ∀ e ∈ L, torusDist l e.1 u ≤ D ∧ torusDist l (edgeTip e.1 e.2) u ≤ D) :
    ∀ x : Torus l, torusDist l (edgeListPerm l L x) x ≤ 2 * D := by
  have hfix : ∀ (M : List (Torus l × Fin 3)),
      (∀ e ∈ M, torusDist l e.1 u ≤ D ∧ torusDist l (edgeTip e.1 e.2) u ≤ D) →
      ∀ x : Torus l, D < torusDist l x u → edgeListPerm l M x = x := by
    intro M
    induction M with
    | nil => intro _ x _; simp [edgeListPerm]
    | cons e rest ih =>
      intro hM x hx
      have hcons : e :: rest = [e] ++ rest := rfl
      rw [hcons, edgeListPerm_append, Equiv.Perm.coe_mul, Function.comp_apply,
        edgeListPerm_singleton]
      have he := hM e (List.mem_cons_self ..)
      have hne1 : x ≠ e.1 := fun h => by subst h; omega
      have hne2 : x ≠ edgeTip e.1 e.2 := fun h => by subst h; omega
      rw [edgeSwapPerm, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (fun e' he' => hM e' (List.mem_cons_of_mem e he')) x hx
  intro x
  by_cases hx : torusDist l x u ≤ D
  · have hinv : torusDist l (edgeListPerm l L x) u ≤ D := by
      by_contra hgt; push Not at hgt
      have hfix' : edgeListPerm l L.reverse (edgeListPerm l L x) = edgeListPerm l L x := by
        apply hfix L.reverse
        · intro e he; exact hL e (List.mem_reverse.mp he)
        · exact hgt
      have hrev : ∀ M : List (Torus l × Fin 3), edgeListPerm l M.reverse * edgeListPerm l M = 1 := by
        intro M
        induction M with
        | nil => simp [edgeListPerm]
        | cons e rest ih =>
          rw [List.reverse_cons, edgeListPerm_append, show e :: rest = [e] ++ rest from rfl,
            edgeListPerm_append, edgeListPerm_singleton]
          calc edgeSwapPerm l e * edgeListPerm l rest.reverse * (edgeListPerm l rest * edgeSwapPerm l e)
              = edgeSwapPerm l e * (edgeListPerm l rest.reverse * edgeListPerm l rest) * edgeSwapPerm l e := by group
            _ = edgeSwapPerm l e * 1 * edgeSwapPerm l e := by rw [ih]
            _ = edgeSwapPerm l e * edgeSwapPerm l e := by rw [mul_one]
            _ = 1 := Equiv.swap_mul_self _ _
      have hcancel : edgeListPerm l L.reverse (edgeListPerm l L x) = x := by
        have := congr_fun (congr_arg DFunLike.coe (hrev L)) x
        simpa [Equiv.Perm.coe_mul] using this
      rw [hcancel] at hfix'
      rw [hfix'] at hx; omega
    calc torusDist l (edgeListPerm l L x) x
        ≤ torusDist l (edgeListPerm l L x) u + torusDist l u x := torusDist_triangle l _ _ _
      _ = torusDist l (edgeListPerm l L x) u + torusDist l x u := by rw [torusDist_comm l u x]
      _ ≤ D + D := Nat.add_le_add hinv hx
      _ = 2 * D := by omega
  · push Not at hx
    rw [hfix L hL x hx, torusDist_self]
    exact Nat.zero_le _

abbrev Grid (l k : ℕ) := Fin k → Torus l

def shiftE0 (l a : ℕ) (u : Torus l) : Torus l :=
  fun d => if d = 0 then u 0 + (a : ZMod (l + 3)) else u d

lemma torusDist_shiftE0_le (l a : ℕ) (ha : a < l + 3) (u : Torus l) :
    torusDist l (shiftE0 l a u) u ≤ a := by
  unfold torusDist
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · simp only [shiftE0, ite_true, zmodDist]
    have h1 : (u 0 - (u 0 + (a : ZMod (l + 3)))) = -(a : ZMod (l + 3)) := by ring
    have h2 : (u 0 + (a : ZMod (l + 3)) - u 0) = (a : ZMod (l + 3)) := by ring
    rw [h1, h2]
    exact (min_le_right _ _).trans (by rw [ZMod.val_natCast_of_lt ha])
  · intro d _ hne; simp [shiftE0, hne, zmodDist_self]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin 3)) h

lemma shiftE0_injective (l : ℕ) (u : Torus l) {a b : ℕ} (ha : a < l + 3) (hb : b < l + 3)
    (heq : shiftE0 l a u = shiftE0 l b u) : a = b := by
  have h0 := congr_fun heq 0
  simp only [shiftE0, ite_true, add_right_inj] at h0
  have hv := congr_arg ZMod.val h0
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private noncomputable def resolvePrefix (l k : ℕ) (hk : k ≤ l + 3) (z : Grid l k) :
    ∀ (j : ℕ) (hj : j ≤ k),
      { g : Fin j → Torus l // Function.Injective g ∧
        ∀ i : Fin j, ∃ a : Fin k, g i = shiftE0 l a.1 (z ⟨i.1, lt_of_lt_of_le i.2 hj⟩) }
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | j + 1, hj =>
    let prev := resolvePrefix l k hk z j (by omega)
    let target := z ⟨j, by omega⟩
    let used : Finset (Torus l) := Finset.univ.image prev.1
    have hcard_used : used.card ≤ j := Finset.card_image_le.trans (by simp)
    have hex : ∃ a : Fin k, shiftE0 l a.1 target ∉ used := by
      by_contra hall; push Not at hall
      let cand : Finset (Torus l) := Finset.univ.image fun a : Fin k => shiftE0 l a.1 target
      have hsub : cand ⊆ used := by
        intro u hu
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        exact hall a
      have hcand : cand.card = k := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b h
          have ha : a.1 < l + 3 := lt_of_lt_of_le a.2 hk
          have hb : b.1 < l + 3 := lt_of_lt_of_le b.2 hk
          exact Fin.ext (shiftE0_injective l target ha hb h)
      have hle := Finset.card_le_card hsub
      omega
    let a0 : Fin k :=
      if target ∉ used then ⟨0, by omega⟩ else Classical.choose hex
    have ha0 : shiftE0 l a0.1 target ∉ used := by
      dsimp only [a0]
      by_cases h0 : target ∉ used
      · rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
        have hsh0 : shiftE0 l 0 target = target := by
          funext d; simp only [shiftE0]; by_cases hd : d = 0 <;> simp [hd]
        rw [hsh0]; exact h0
      · rw [ite_eq_right_iff.mpr fun h => absurd h h0]
        exact Classical.choose_spec hex
    let g' : Fin (j + 1) → Torus l := fun i =>
      if hi : i.1 < j then prev.1 ⟨i.1, hi⟩ else shiftE0 l a0.1 target
    ⟨g', by
      intro i₁ i₂ heq
      dsimp only [g'] at heq
      by_cases h1 : i₁.1 < j <;> by_cases h2 : i₂.1 < j
      · simp only [h1, h2, ↓reduceDIte] at heq
        have h12 : (⟨i₁.1, h1⟩ : Fin j) = ⟨i₂.1, h2⟩ := prev.2.1 heq
        have hval : i₁.1 = i₂.1 := congr_arg (Fin.val : Fin j → ℕ) h12
        exact Fin.ext hval
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact absurd (heq ▸ Finset.mem_image_of_mem prev.1 (Finset.mem_univ (⟨i₁.1, h1⟩ : Fin j))) ha0
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact absurd (heq.symm ▸ Finset.mem_image_of_mem prev.1 (Finset.mem_univ (⟨i₂.1, h2⟩ : Fin j))) ha0
      · exact Fin.ext (by omega),
     fun i => by
      dsimp only [g']
      by_cases hi : i.1 < j
      · simp only [hi, ↓reduceDIte]; exact prev.2.2 ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]
        have hi_lt : i.1 < j + 1 := i.2
        have hji : j = i.1 := by omega
        have heq_j : (⟨j, by omega⟩ : Fin k) = ⟨i.1, lt_of_lt_of_le i.2 hj⟩ := Fin.ext hji
        exact ⟨a0, by dsimp only [target]; rw [heq_j]⟩⟩

noncomputable def resolveGrid (l k : ℕ) (hk : k ≤ l + 3) (z : Grid l k) : OmegaK l k :=
  let r := resolvePrefix l k hk z k le_rfl
  ⟨r.1, r.2.1⟩

lemma resolveGrid_shift (l k : ℕ) (hk : k ≤ l + 3) (z : Grid l k) (i : Fin k) :
    ∃ a : Fin k, (resolveGrid l k hk z).1 i = shiftE0 l a.1 (z i) :=
  (resolvePrefix l k hk z k le_rfl).2.2 i

lemma torusDist_resolveGrid_le (l k : ℕ) (hk : k ≤ l + 3) (z : Grid l k) (i : Fin k) :
    torusDist l ((resolveGrid l k hk z).1 i) (z i) ≤ k := by
  obtain ⟨a, ha⟩ := resolveGrid_shift l k hk z i
  rw [ha]
  exact (torusDist_shiftE0_le l a.1 (lt_of_lt_of_le a.2 hk) (z i)).trans a.2.le

lemma resolveGrid_of_injective (l k : ℕ) (hk : k ≤ l + 3) {z : Grid l k}
    (hz : Function.Injective z) : (resolveGrid l k hk z).1 = z := by
  have hrec : ∀ j (hj : j ≤ k) (i : Fin j),
      (resolvePrefix l k hk z j hj).1 i = z ⟨i.1, by omega⟩ := by
    intro j
    induction j with
    | zero => intro _ i; exact i.elim0
    | succ m ih =>
      intro hm i
      dsimp only [resolvePrefix]
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceDIte]; exact ih (by omega) ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]
        have hnot : z ⟨m, by omega⟩ ∉ Finset.univ.image (resolvePrefix l k hk z m (by omega)).1 := by
          intro hmem
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
          rw [ih (by omega) r] at hr
          have := congr_arg Fin.val (hz hr)
          dsimp only at this; omega
        rw [ite_eq_left_iff.mpr fun h => absurd hnot h]
        have hsh0 : shiftE0 l 0 (z ⟨m, by omega⟩) = z ⟨m, by omega⟩ := by
          funext d; simp only [shiftE0]; by_cases hd : d = 0 <;> simp [hd]
        rw [hsh0]
        have hi_lt : i.1 < m + 1 := i.2
        congr 1; exact Fin.ext (by dsimp only; omega)
  funext i
  exact hrec k le_rfl i

noncomputable def extStar (l k : ℕ) (hk : k ≤ l + 3) (f : ESpace (OmegaK l k)) : Grid l k → ℝ :=
  fun z => f.ofLp (resolveGrid l k hk z)

noncomputable def freeEnergy (l k : ℕ) (g : Grid l k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ z : Grid l k, ∑ j : Fin k, ∑ d : Fin 3,
    (g (Function.update z j (edgeTip (z j) d)) - g z) ^ 2

lemma extStar_norm_sq_le (l k : ℕ) (hk : k ≤ l + 3) (f : ESpace (OmegaK l k)) :
    ∑ z : Grid l k, (extStar l k hk f z) ^ 2 ≤ ((k : ℝ) ^ k) * ‖f‖ ^ 2 := by
  unfold extStar
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := resolveGrid l k hk), norm_sq_eq_sum,
    Finset.mul_sum]
  apply Finset.sum_le_sum; intro ω _
  have hconst : ∀ z ∈ Finset.univ.filter (fun z => resolveGrid l k hk z = ω),
      (f.ofLp (resolveGrid l k hk z)) ^ 2 = (f.ofLp ω) ^ 2 := fun z hz => by
    rw [(Finset.mem_filter.mp hz).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hcard : (Finset.univ.filter fun z : Grid l k => resolveGrid l k hk z = ω).card ≤ k ^ k := by
    let pre : (Fin k → Fin k) → Grid l k := fun a i d =>
      if d = 0 then ω.1 i 0 - ((a i).1 : ZMod (l + 3)) else ω.1 i d
    have hsub : (Finset.univ.filter fun z : Grid l k => resolveGrid l k hk z = ω) ⊆
        Finset.univ.image pre := by
      intro z hz
      have hres : resolveGrid l k hk z = ω := (Finset.mem_filter.mp hz).2
      refine Finset.mem_image.mpr ⟨fun i => Classical.choose (resolveGrid_shift l k hk z i),
        Finset.mem_univ _, ?_⟩
      funext i d
      have ha := Classical.choose_spec (resolveGrid_shift l k hk z i)
      have hres' : (resolveGrid l k hk z).1 i = ω.1 i := congr_fun (congr_arg Subtype.val hres) i
      have hd := congr_fun (hres'.symm.trans ha) d
      dsimp only [pre, shiftE0] at hd ⊢
      split_ifs at hd ⊢ with h0
      · subst h0; rw [hd]; ring
      · exact hd
    calc (Finset.univ.filter fun z : Grid l k => resolveGrid l k hk z = ω).card
        ≤ (Finset.univ.image pre).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k → Fin k)).card := Finset.card_image_le
      _ = k ^ k := by simp
  exact_mod_cast hcard

noncomputable def extConst (k : ℕ) : ℝ :=
  let B : ℕ := 3 ^ (k + 1) * (k + 1)
  let D : ℕ := B + k + 1
  let R : ℕ := B + 2 * D
  let Lmax : ℕ := k * (2 * D)
  2 * (Lmax : ℝ) * ((k * 3 * ((2 * R + 1) ^ 3) ^ k * Lmax : ℕ) : ℝ) + 1

lemma extConst_pos (k : ℕ) : 0 < extConst k := by
  unfold extConst; positivity

theorem extStar_freeEnergy_le (l k : ℕ) (hk : k ≤ l + 3) (f : ESpace (OmegaK l k)) :
    freeEnergy l k (extStar l k hk f) ≤
      extConst k * inner ℝ f (torusGen l (omegaAct l k) f) := by
  let B : ℕ := 3 ^ (k + 1) * (k + 1)
  let D : ℕ := B + k + 1
  let R : ℕ := B + 2 * D
  let Lmax : ℕ := k * (2 * D)
  have hroute : ∀ (z : Grid l k) (j0 : Fin k) (d0 : Fin 3),
      let z' := Function.update z j0 (edgeTip (z j0) d0)
      ∃ L : List (Torus l × Fin 3),
        (omegaAct l k).act (edgeListPerm l L) (resolveGrid l k hk z) = resolveGrid l k hk z' ∧
        L.length ≤ Lmax ∧
        ∀ s : Fin L.length,
          let ωs := (omegaAct l k).act (edgeListPerm l (L.take s.1)) (resolveGrid l k hk z)
          ∀ i : Fin k, torusDist l (ωs.1 i) (z i) ≤ R := by
    intro z j0 d0 z'
    let y := resolveGrid l k hk z
    let y' := resolveGrid l k hk z'
    have hy_z : ∀ i : Fin k, torusDist l (y.1 i) (z i) ≤ k := torusDist_resolveGrid_le l k hk z
    have hy'_z : ∀ i : Fin k, torusDist l (y'.1 i) (z i) ≤ k + 1 := fun i => by
      have h1 : torusDist l (y'.1 i) (z' i) ≤ k := torusDist_resolveGrid_le l k hk z' i
      have h2 : torusDist l (z' i) (z i) ≤ 1 := by
        dsimp only [z']
        by_cases hi : i = j0
        · subst hi; rw [Function.update_self, torusDist_comm, torusDist_edgeTip]
        · rw [Function.update_of_ne hi, torusDist_self]; exact Nat.zero_le _
      exact (torusDist_triangle l (y'.1 i) (z' i) (z i)).trans (by omega)
    have hrec : ∀ m : ℕ, m ≤ k →
        ∃ L : List (Torus l × Fin 3),
          let w := (omegaAct l k).act (edgeListPerm l L) y
          (∀ i : Fin k, i.1 < m → w.1 i = y'.1 i) ∧
          (∀ i : Fin k, torusDist l (w.1 i) (z i) ≤ 3 ^ (m + 1) * (k + 1)) ∧
          L.length ≤ m * (2 * D) ∧
          ∀ s : Fin L.length,
            let ωs := (omegaAct l k).act (edgeListPerm l (L.take s.1)) y
            ∀ i : Fin k, torusDist l (ωs.1 i) (z i) ≤ R := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨[], fun _ hi => by omega, fun i => ?_, by simp, fun s => by simp at s; exact s.elim0⟩
        have hle3 : k ≤ 3 ^ (0 + 1) * (k + 1) := by norm_num; omega
        simpa [edgeListPerm, (omegaAct l k).act_one] using (hy_z i).trans hle3
      | succ m ih =>
        intro hm
        obtain ⟨L1, hagree1, hdist1, hlen1, hpref1⟩ := ih (by omega)
        let w1 := (omegaAct l k).act (edgeListPerm l L1) y
        let im : Fin k := ⟨m, by omega⟩
        let u := w1.1 im
        let v := y'.1 im
        have hBm : 3 ^ (m + 1) * (k + 1) ≤ B := by
          dsimp [B]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have huv : torusDist l u v ≤ D := by
          have h1 : torusDist l u (z im) ≤ B := (hdist1 im).trans hBm
          have h2 : torusDist l (z im) v ≤ k + 1 := by rw [torusDist_comm]; exact hy'_z im
          exact (torusDist_triangle l u (z im) v).trans (by dsimp [D]; omega)
        obtain ⟨L2, hL2_perm, hL2_len, hL2_bd⟩ := exists_swapEdges_aux l (torusDist l u v) u v rfl
        refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
        · intro i hi
          have hw2 : (omegaAct l k).act (edgeListPerm l (L1 ++ L2)) y =
              (omegaAct l k).act (Equiv.swap u v) w1 := by
            rw [edgeListPerm_append, hL2_perm, (omegaAct l k).act_mul]
          rw [hw2]
          dsimp only [omegaAct, Function.comp_apply]
          by_cases him : i.1 = m
          · have hi_eq : i = im := Fin.ext him
            rw [hi_eq]; simp [u, v]
          · have hlt : i.1 < m := by omega
            have h1 : w1.1 i = y'.1 i := hagree1 i hlt
            have hne1 : w1.1 i ≠ u := fun h => him (congr_arg Fin.val (w1.2 h))
            have hne2 : w1.1 i ≠ v := fun h => him (congr_arg Fin.val (y'.2 (h1.symm.trans h)))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, h1]
        · intro i
          have hw2 : (omegaAct l k).act (edgeListPerm l (L1 ++ L2)) y =
              (omegaAct l k).act (Equiv.swap u v) w1 := by
            rw [edgeListPerm_append, hL2_perm, (omegaAct l k).act_mul]
          rw [hw2]
          dsimp only [omegaAct, Function.comp_apply]
          by_cases h1 : w1.1 i = u
          · rw [h1, Equiv.swap_apply_left]
            have hi_eq : i = im := w1.2 h1
            rw [hi_eq]
            exact (hy'_z im).trans (by
              have : 1 ≤ 3 ^ (m + 2) := Nat.one_le_pow _ _ (by omega)
              nlinarith)
          · by_cases h2 : w1.1 i = v
            · rw [h2, Equiv.swap_apply_right]
              have hd1 : torusDist l u (z im) ≤ 3 ^ (m + 1) * (k + 1) := hdist1 im
              have hd2 : torusDist l (z im) v ≤ k + 1 := by rw [torusDist_comm]; exact hy'_z im
              have hd3 : torusDist l v (z i) ≤ 3 ^ (m + 1) * (k + 1) := by rw [← h2]; exact hdist1 i
              have htri := (torusDist_triangle l u (z im) (z i)).trans
                (Nat.add_le_add_left (torusDist_triangle l (z im) v (z i)) _)
              have h3pos : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
              have hpow : 3 ^ (m + 1 + 1) * (k + 1) = 3 * (3 ^ (m + 1) * (k + 1)) := by rw [pow_succ]; ring
              have h1le : k + 1 ≤ 3 ^ (m + 1) * (k + 1) := Nat.le_mul_of_pos_left _ h3pos
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              exact (hdist1 i).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
        · rw [List.length_append]
          have : L2.length ≤ 2 * D := hL2_len.trans (Nat.mul_le_mul_left 2 huv)
          have hmul : (m + 1) * (2 * D) = m * (2 * D) + 2 * D := Nat.succ_mul m (2 * D)
          omega
        · intro s ωs i
          dsimp only [ωs]
          by_cases hs : s.1 < L1.length
          · have htake : (L1 ++ L2).take s.1 = L1.take s.1 := by
              rw [List.take_append, show s.1 - L1.length = 0 by omega, List.take_zero, List.append_nil]
            simpa only [htake] using hpref1 ⟨s.1, hs⟩ i
          · have htake : (L1 ++ L2).take s.1 = L1 ++ L2.take (s.1 - L1.length) := by
              rw [List.take_append, List.take_of_length_le (by omega)]
            rw [htake, edgeListPerm_append, (omegaAct l k).act_mul]
            dsimp only [omegaAct, Function.comp_apply]
            have hsub_bd : ∀ e ∈ L2.take (s.1 - L1.length),
                torusDist l e.1 u ≤ torusDist l u v ∧
                torusDist l (edgeTip e.1 e.2) u ≤ torusDist l u v :=
              fun e he => hL2_bd e (List.mem_of_mem_take he)
            have hmv := edgeListPerm_move_bound l hsub_bd (w1.1 i)
            have h1 : torusDist l (w1.1 i) (z i) ≤ B := (hdist1 i).trans hBm
            have htri := torusDist_triangle l (edgeListPerm l (L2.take (s.1 - L1.length)) (w1.1 i)) (w1.1 i) (z i)
            change torusDist l (edgeListPerm l (L2.take (s.1 - L1.length)) (w1.1 i)) (z i) ≤ R
            dsimp only [R]
            omega
    obtain ⟨L, hagree, _, hlen, hpref⟩ := hrec k le_rfl
    refine ⟨L, ?_, hlen, hpref⟩
    apply Subtype.ext; funext i
    exact hagree i i.2
  have hmain_sum :
      ∑ z : Grid l k, ∑ j0 : Fin k, ∑ d0 : Fin 3,
        (extStar l k hk f (Function.update z j0 (edgeTip (z j0) d0)) - extStar l k hk f z) ^ 2 ≤
      (Lmax : ℝ) * ((k * 3 * ((2 * R + 1) ^ 3) ^ k * Lmax : ℕ) : ℝ) *
        ∑ e : Torus l × Fin 3, ∑ ω : OmegaK l k,
          (f.ofLp ((omegaAct l k).act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω) - f.ofLp ω) ^ 2 := by
    let getL : Grid l k → Fin k → Fin 3 → List (Torus l × Fin 3) := fun z j0 d0 =>
      Classical.choose (hroute z j0 d0)
    have hgetL_spec : ∀ z j0 d0,
        (omegaAct l k).act (edgeListPerm l (getL z j0 d0)) (resolveGrid l k hk z) =
          resolveGrid l k hk (Function.update z j0 (edgeTip (z j0) d0)) ∧
        (getL z j0 d0).length ≤ Lmax ∧
        ∀ s : Fin (getL z j0 d0).length,
          let ωs := (omegaAct l k).act (edgeListPerm l ((getL z j0 d0).take s.1)) (resolveGrid l k hk z)
          ∀ i : Fin k, torusDist l (ωs.1 i) (z i) ≤ R :=
      fun z j0 d0 => Classical.choose_spec (hroute z j0 d0)
    have hstep_cs : ∀ z j0 d0,
        (extStar l k hk f (Function.update z j0 (edgeTip (z j0) d0)) - extStar l k hk f z) ^ 2 ≤
        (Lmax : ℝ) * ∑ s : Fin (getL z j0 d0).length,
          let e := (getL z j0 d0)[s.1]
          let ωs := (omegaAct l k).act (edgeListPerm l ((getL z j0 d0).take s.1)) (resolveGrid l k hk z)
          (f.ofLp ((omegaAct l k).act (Equiv.swap e.1 (edgeTip e.1 e.2)) ωs) - f.ofLp ωs) ^ 2 := by
      intro z j0 d0
      let L := getL z j0 d0
      have hspec := hgetL_spec z j0 d0
      let seq : ℕ → OmegaK l k := fun s =>
        (omegaAct l k).act (edgeListPerm l (L.take s)) (resolveGrid l k hk z)
      have hseq0 : seq 0 = resolveGrid l k hk z := by
        simp [seq, edgeListPerm, (omegaAct l k).act_one]
      have hseqEnd : seq L.length = resolveGrid l k hk (Function.update z j0 (edgeTip (z j0) d0)) := by
        dsimp only [seq]; rw [List.take_length]; exact hspec.1
      have hseqStep : ∀ s : Fin L.length,
          seq (s.1 + 1) = (omegaAct l k).act (edgeSwapPerm l L[s.1]) (seq s.1) := by
        intro s
        dsimp only [seq]
        rw [List.take_succ_eq_append_getElem s.2, edgeListPerm_append, edgeListPerm_singleton,
          (omegaAct l k).act_mul]
      have htele : extStar l k hk f (Function.update z j0 (edgeTip (z j0) d0)) - extStar l k hk f z =
          ∑ s : Fin L.length, (f.ofLp (seq (s.1 + 1)) - f.ofLp (seq s.1)) := by
        unfold extStar
        rw [← hseqEnd, ← hseq0]
        have h1 : ∀ n : ℕ, ∑ s ∈ Finset.range n, (f.ofLp (seq (s + 1)) - f.ofLp (seq s)) =
            f.ofLp (seq n) - f.ofLp (seq 0) := by
          intro n
          induction n with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        rw [← h1 L.length, ← Fin.sum_univ_eq_sum_range (fun s => f.ofLp (seq (s + 1)) - f.ofLp (seq s))]
      rw [htele]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L.length)))
        (f := fun s : Fin L.length => f.ofLp (seq (s.1 + 1)) - f.ofLp (seq s.1))
      rw [Finset.card_univ, Fintype.card_fin] at hcs
      have hlenR : (L.length : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hspec.2.1
      calc (∑ s : Fin L.length, (f.ofLp (seq (s.1 + 1)) - f.ofLp (seq s.1))) ^ 2
          ≤ (L.length : ℝ) * ∑ s : Fin L.length, (f.ofLp (seq (s.1 + 1)) - f.ofLp (seq s.1)) ^ 2 := hcs
        _ ≤ (Lmax : ℝ) * ∑ s : Fin L.length, (f.ofLp (seq (s.1 + 1)) - f.ofLp (seq s.1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hlenR (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (Lmax : ℝ) * ∑ s : Fin L.length,
              (f.ofLp ((omegaAct l k).act (Equiv.swap L[s.1].1 (edgeTip L[s.1].1 L[s.1].2)) (seq s.1)) -
                f.ofLp (seq s.1)) ^ 2 := by
            congr 1; apply Finset.sum_congr rfl; intro s _
            rw [hseqStep s]; rfl
    have hsum1 : ∑ z : Grid l k, ∑ j0 : Fin k, ∑ d0 : Fin 3,
          (extStar l k hk f (Function.update z j0 (edgeTip (z j0) d0)) - extStar l k hk f z) ^ 2 ≤
        (Lmax : ℝ) * ∑ z : Grid l k, ∑ j0 : Fin k, ∑ d0 : Fin 3, ∑ s : Fin (getL z j0 d0).length,
          let e := (getL z j0 d0)[s.1]
          let ωs := (omegaAct l k).act (edgeListPerm l ((getL z j0 d0).take s.1)) (resolveGrid l k hk z)
          (f.ofLp ((omegaAct l k).act (Equiv.swap e.1 (edgeTip e.1 e.2)) ωs) - f.ofLp ωs) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j0 _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun d0 _ => hstep_cs z j0 d0
    refine hsum1.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    let Idx := Σ p : Grid l k × Fin k × Fin 3, Fin (getL p.1 p.2.1 p.2.2).length
    let mapE : Idx → (Torus l × Fin 3) × OmegaK l k := fun q =>
      ((getL q.1.1 q.1.2.1 q.1.2.2)[q.2.1],
       (omegaAct l k).act (edgeListPerm l ((getL q.1.1 q.1.2.1 q.1.2.2).take q.2.1))
         (resolveGrid l k hk q.1.1))
    let term : (Torus l × Fin 3) × OmegaK l k → ℝ := fun p =>
      (f.ofLp ((omegaAct l k).act (Equiv.swap p.1.1 (edgeTip p.1.1 p.1.2)) p.2) - f.ofLp p.2) ^ 2
    have hflat : ∑ z : Grid l k, ∑ j0 : Fin k, ∑ d0 : Fin 3, ∑ s : Fin (getL z j0 d0).length,
          term (mapE ⟨(z, j0, d0), s⟩) = ∑ q : Idx, term (mapE q) := by
      rw [Fintype.sum_sigma, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro z _
      rw [Fintype.sum_prod_type]
    have hfib_le : ∀ p : (Torus l × Fin 3) × OmegaK l k,
        (Finset.univ.filter fun q : Idx => mapE q = p).card ≤
          k * 3 * ((2 * R + 1) ^ 3) ^ k * Lmax := by
      intro p
      let BallZ : Finset (Grid l k) :=
        Fintype.piFinset fun i : Fin k =>
          Finset.univ.filter fun u : Torus l => torusDist l u (p.2.1 i) ≤ R
      have hBallZ_card : BallZ.card ≤ ((2 * R + 1) ^ 3) ^ k := by
        rw [Fintype.card_piFinset]
        calc ∏ i : Fin k, (Finset.univ.filter fun u : Torus l => torusDist l u (p.2.1 i) ≤ R).card
            ≤ ∏ _i : Fin k, (2 * R + 1) ^ 3 :=
              Finset.prod_le_prod fun i _ => card_torusBall_le l R (p.2.1 i)
          _ = ((2 * R + 1) ^ 3) ^ k := by simp
      let enc : Idx → (Grid l k × Fin k × Fin 3) × Fin Lmax := fun q =>
        (q.1, ⟨q.2.1, lt_of_lt_of_le q.2.2 (hgetL_spec q.1.1 q.1.2.1 q.1.2.2).2.1⟩)
      have henc_inj : Function.Injective enc := fun q₁ q₂ h => by
        have h1 : q₁.1 = q₂.1 := (Prod.ext_iff.mp h).1
        have h2 : q₁.2.1 = q₂.2.1 := congr_arg Fin.val (Prod.ext_iff.mp h).2
        cases q₁; cases q₂; dsimp only at h1 h2; subst h1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
      let Target := ((BallZ ×ˢ (Finset.univ : Finset (Fin k))) ×ˢ (Finset.univ : Finset (Fin 3))) ×ˢ
        (Finset.univ : Finset (Fin Lmax))
      have hsub : (Finset.univ.filter fun q : Idx => mapE q = p).image
          (fun q => (((q.1.1, q.1.2.1), q.1.2.2),
            (⟨q.2.1, lt_of_lt_of_le q.2.2 (hgetL_spec q.1.1 q.1.2.1 q.1.2.2).2.1⟩ : Fin Lmax))) ⊆ Target := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
        have hmp : mapE q = p := (Finset.mem_filter.mp hq).2
        have hω : (omegaAct l k).act (edgeListPerm l ((getL q.1.1 q.1.2.1 q.1.2.2).take q.2.1))
            (resolveGrid l k hk q.1.1) = p.2 := congr_arg Prod.snd hmp
        have hz_ball : q.1.1 ∈ BallZ := by
          refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hd := (hgetL_spec q.1.1 q.1.2.1 q.1.2.2).2.2 q.2 i
          rw [hω] at hd
          rwa [torusDist_comm]
        simp only [Target, Finset.mem_product, Finset.mem_univ, and_true]
        exact hz_ball
      have hcard_img : ((Finset.univ.filter fun q : Idx => mapE q = p).image
          (fun q => (((q.1.1, q.1.2.1), q.1.2.2),
            (⟨q.2.1, lt_of_lt_of_le q.2.2 (hgetL_spec q.1.1 q.1.2.1 q.1.2.2).2.1⟩ : Fin Lmax)))).card =
          (Finset.univ.filter fun q : Idx => mapE q = p).card := by
        apply Finset.card_image_of_injective
        intro q₁ q₂ h
        have h1 : q₁.1.1 = q₂.1.1 := congr_arg (fun t => t.1.1.1) h
        have h2 : q₁.1.2.1 = q₂.1.2.1 := congr_arg (fun t => t.1.1.2) h
        have h3 : q₁.1.2.2 = q₂.1.2.2 := congr_arg (fun t => t.1.2) h
        have h4 : q₁.2.1 = q₂.2.1 := congr_arg (fun t => t.2.1) h
        have hp_eq : q₁.1 = q₂.1 := Prod.ext h1 (Prod.ext h2 h3)
        cases q₁; cases q₂; dsimp only at hp_eq h4; subst hp_eq
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h4))
      calc (Finset.univ.filter fun q : Idx => mapE q = p).card
          ≤ Target.card := hcard_img ▸ Finset.card_le_card hsub
        _ = BallZ.card * k * 3 * Lmax := by simp [Target]
        _ ≤ ((2 * R + 1) ^ 3) ^ k * k * 3 * Lmax := by
            have := Nat.mul_le_mul_right Lmax (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right k hBallZ_card))
            exact this
        _ = k * 3 * ((2 * R + 1) ^ 3) ^ k * Lmax := by ring
    change ∑ z : Grid l k, ∑ j0 : Fin k, ∑ d0 : Fin 3, ∑ s : Fin (getL z j0 d0).length,
        term (mapE ⟨(z, j0, d0), s⟩) ≤ _
    rw [hflat, ← Finset.sum_fiberwise (s := Finset.univ) (g := mapE), ← Fintype.sum_prod_type',
      Finset.mul_sum]
    apply Finset.sum_le_sum; intro p _
    have hconst : ∀ q ∈ Finset.univ.filter (fun q => mapE q = p), term (mapE q) = term p :=
      fun q hq => by rw [(Finset.mem_filter.mp hq).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le p) (sq_nonneg _)
  have hener_eq : inner ℝ f (torusGen l (omegaAct l k) f) =
      (1 / 4 : ℝ) * ∑ e : Torus l × Fin 3, ∑ ω : OmegaK l k,
        (f.ofLp ((omegaAct l k).act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω) - f.ofLp ω) ^ 2 := by
    rw [torusGen_inner_eq_sum_hForm]
    unfold hForm
    rw [← Finset.mul_sum]
  have hener_nn : 0 ≤ inner ℝ f (torusGen l (omegaAct l k) f) := by
    rw [hener_eq]; positivity
  have hconst_eq : extConst k =
      2 * (Lmax : ℝ) * ((k * 3 * ((2 * R + 1) ^ 3) ^ k * Lmax : ℕ) : ℝ) + 1 := rfl
  unfold freeEnergy
  rw [hconst_eq]
  have hsum4 : ∑ e : Torus l × Fin 3, ∑ ω : OmegaK l k,
      (f.ofLp ((omegaAct l k).act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω) - f.ofLp ω) ^ 2 =
      4 * inner ℝ f (torusGen l (omegaAct l k) f) := by linarith
  rw [hsum4] at hmain_sum
  have h1 := mul_le_mul_of_nonneg_left hmain_sum (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hrew : (1 / 2 : ℝ) * ((Lmax : ℝ) * ((k * 3 * ((2 * R + 1) ^ 3) ^ k * Lmax : ℕ) : ℝ) *
      (4 * inner ℝ f (torusGen l (omegaAct l k) f))) =
      2 * (Lmax : ℝ) * ((k * 3 * ((2 * R + 1) ^ 3) ^ k * Lmax : ℕ) : ℝ) *
        inner ℝ f (torusGen l (omegaAct l k) f) := by ring
  rw [hrew] at h1
  linarith

def SepGrid (l k : ℕ) : Finset (Grid l k) :=
  Finset.univ.filter fun z : Grid l k =>
    ∀ i j : Fin k, i ≠ j → 2 ≤ torusDist l (z i) (z j)

lemma sepFreeEnergy_le_torusGen (l k : ℕ) (hk : k ≤ l + 3) (f : ESpace (OmegaK l k)) :
    (1 / 2 : ℝ) * ∑ z ∈ SepGrid l k, ∑ j : Fin k, ∑ d : Fin 3,
      (extStar l k hk f (Function.update z j (edgeTip (z j) d)) - extStar l k hk f z) ^ 2 ≤
      inner ℝ f (torusGen l (omegaAct l k) f) := by
  have hsep_inj : ∀ z ∈ SepGrid l k, Function.Injective z := fun z hz i j hij => by
    by_contra hne
    have h2 := (Finset.mem_filter.mp hz).2 i j hne
    rw [hij, torusDist_self] at h2; omega
  have hupd_inj : ∀ z ∈ SepGrid l k, ∀ j d, Function.Injective (Function.update z j (edgeTip (z j) d)) := by
    intro z hz j d i₁ i₂ heq
    by_contra hne
    by_cases h1 : i₁ = j
    · subst h1
      have h2 : i₂ ≠ i₁ := Ne.symm hne
      rw [Function.update_self, Function.update_of_ne h2] at heq
      have hd := (Finset.mem_filter.mp hz).2 i₁ i₂ hne
      rw [← heq, torusDist_edgeTip] at hd; omega
    · by_cases h2 : i₂ = j
      · subst h2
        rw [Function.update_self, Function.update_of_ne h1] at heq
        have hd := (Finset.mem_filter.mp hz).2 i₂ i₁ (Ne.symm hne)
        rw [heq, torusDist_edgeTip] at hd; omega
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at heq
        exact hne (hsep_inj z hz heq)
  let P := (SepGrid l k ×ˢ (Finset.univ : Finset (Fin k))) ×ˢ (Finset.univ : Finset (Fin 3))
  let toPair1 : (Grid l k × Fin k) × Fin 3 → (Torus l × Fin 3) × OmegaK l k := fun q =>
    ((q.1.1 q.1.2, q.2), resolveGrid l k hk q.1.1)
  let toPair2 : (Grid l k × Fin k) × Fin 3 → (Torus l × Fin 3) × OmegaK l k := fun q =>
    ((q.1.1 q.1.2, q.2),
      (omegaAct l k).act (Equiv.swap (q.1.1 q.1.2) (edgeTip (q.1.1 q.1.2) q.2))
        (resolveGrid l k hk q.1.1))
  have hact_eq : ∀ q ∈ P,
      (omegaAct l k).act (Equiv.swap (q.1.1 q.1.2) (edgeTip (q.1.1 q.1.2) q.2))
        (resolveGrid l k hk q.1.1) =
      resolveGrid l k hk (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) := by
    intro q hq
    have hz : q.1.1 ∈ SepGrid l k := (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1
    apply Subtype.ext; funext i
    rw [resolveGrid_of_injective l k hk (hupd_inj q.1.1 hz q.1.2 q.2)]
    dsimp only [omegaAct, Function.comp_apply]
    rw [resolveGrid_of_injective l k hk (hsep_inj q.1.1 hz)]
    by_cases hi : i = q.1.2
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      have hne1 : q.1.1 i ≠ q.1.1 q.1.2 := fun h => hi (hsep_inj q.1.1 hz h)
      have hne2 : q.1.1 i ≠ edgeTip (q.1.1 q.1.2) q.2 := fun h => by
        have hd := (Finset.mem_filter.mp hz).2 q.1.2 i (Ne.symm hi)
        rw [h, torusDist_edgeTip] at hd; omega
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hinj1 : Set.InjOn toPair1 P := by
    intro q₁ h1 q₂ h2 heq
    have hz1 : q₁.1.1 ∈ SepGrid l k := (Finset.mem_product.mp (Finset.mem_product.mp h1).1).1
    have hz2 : q₂.1.1 ∈ SepGrid l k := (Finset.mem_product.mp (Finset.mem_product.mp h2).1).1
    have hω : resolveGrid l k hk q₁.1.1 = resolveGrid l k hk q₂.1.1 := congr_arg Prod.snd heq
    have hz_eq : q₁.1.1 = q₂.1.1 := by
      have := congr_arg Subtype.val hω
      rwa [resolveGrid_of_injective l k hk (hsep_inj _ hz1),
        resolveGrid_of_injective l k hk (hsep_inj _ hz2)] at this
    have hd_eq : q₁.2 = q₂.2 := congr_arg (fun p => p.1.2) heq
    have hu_eq : q₁.1.1 q₁.1.2 = q₂.1.1 q₂.1.2 := congr_arg (fun p => p.1.1) heq
    rw [hz_eq] at hu_eq
    have hj_eq : q₁.1.2 = q₂.1.2 := hsep_inj _ hz2 hu_eq
    exact Prod.ext (Prod.ext hz_eq hj_eq) hd_eq
  have hinj2 : Set.InjOn toPair2 P := by
    intro q₁ h1 q₂ h2 heq
    have he_eq : (q₁.1.1 q₁.1.2, q₁.2) = (q₂.1.1 q₂.1.2, q₂.2) := congr_arg Prod.fst heq
    have hω_eq : (omegaAct l k).act (Equiv.swap (q₁.1.1 q₁.1.2) (edgeTip (q₁.1.1 q₁.1.2) q₁.2))
        (resolveGrid l k hk q₁.1.1) =
        (omegaAct l k).act (Equiv.swap (q₂.1.1 q₂.1.2) (edgeTip (q₂.1.1 q₂.1.2) q₂.2))
        (resolveGrid l k hk q₂.1.1) := congr_arg Prod.snd heq
    have he1 : q₁.1.1 q₁.1.2 = q₂.1.1 q₂.1.2 := congr_arg (fun p : Torus l × Fin 3 => p.1) he_eq
    have he2 : q₁.2 = q₂.2 := congr_arg (fun p : Torus l × Fin 3 => p.2) he_eq
    rw [he1, he2] at hω_eq
    have hres : resolveGrid l k hk q₁.1.1 = resolveGrid l k hk q₂.1.1 := by
      have := congr_arg ((omegaAct l k).act (Equiv.swap (q₂.1.1 q₂.1.2) (edgeTip (q₂.1.1 q₂.1.2) q₂.2))) hω_eq
      simpa only [← (omegaAct l k).act_mul, Equiv.swap_mul_self, (omegaAct l k).act_one] using this
    exact hinj1 h1 h2 (Prod.ext he_eq hres)
  have hdisj : Disjoint (P.image toPair1) (P.image toPair2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q₁, h1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨q₂, h2, heq⟩ := Finset.mem_image.mp hp2
    have hz1 : q₁.1.1 ∈ SepGrid l k := (Finset.mem_product.mp (Finset.mem_product.mp h1).1).1
    have hz2 : q₂.1.1 ∈ SepGrid l k := (Finset.mem_product.mp (Finset.mem_product.mp h2).1).1
    have he_eq : q₂.1.1 q₂.1.2 = q₁.1.1 q₁.1.2 := congr_arg (fun p => p.1.1) heq
    have hω_eq : (omegaAct l k).act (Equiv.swap (q₂.1.1 q₂.1.2) (edgeTip (q₂.1.1 q₂.1.2) q₂.2))
        (resolveGrid l k hk q₂.1.1) = resolveGrid l k hk q₁.1.1 := congr_arg Prod.snd heq
    rw [hact_eq q₂ h2] at hω_eq
    have hval := congr_fun (congr_arg Subtype.val hω_eq) q₁.1.2
    rw [resolveGrid_of_injective l k hk (hupd_inj _ hz2 _ _),
      resolveGrid_of_injective l k hk (hsep_inj _ hz1)] at hval
    by_cases hij : q₁.1.2 = q₂.1.2
    · rw [hij, Function.update_self] at hval
      rw [hij] at he_eq
      exact edgeTip_ne_self l (q₂.1.1 q₂.1.2) q₂.2 (hval.trans he_eq.symm)
    · rw [Function.update_of_ne hij] at hval
      exact hij (hsep_inj _ hz2 (hval.trans he_eq.symm))
  let term : (Torus l × Fin 3) × OmegaK l k → ℝ := fun p =>
    (f.ofLp ((omegaAct l k).act (Equiv.swap p.1.1 (edgeTip p.1.1 p.1.2)) p.2) - f.ofLp p.2) ^ 2
  have hsum_img1 : ∑ p ∈ P.image toPair1, term p =
      ∑ z ∈ SepGrid l k, ∑ j : Fin k, ∑ d : Fin 3,
        (extStar l k hk f (Function.update z j (edgeTip (z j) d)) - extStar l k hk f z) ^ 2 := by
    rw [Finset.sum_image hinj1]
    have hP : ∑ q ∈ P, term (toPair1 q) = ∑ q ∈ P,
        (extStar l k hk f (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) -
          extStar l k hk f q.1.1) ^ 2 := by
      apply Finset.sum_congr rfl; intro q hq
      dsimp only [term, toPair1, extStar]
      rw [hact_eq q hq]
    rw [hP, Finset.sum_product, Finset.sum_product]
  have hsum_img2 : ∑ p ∈ P.image toPair2, term p =
      ∑ z ∈ SepGrid l k, ∑ j : Fin k, ∑ d : Fin 3,
        (extStar l k hk f (Function.update z j (edgeTip (z j) d)) - extStar l k hk f z) ^ 2 := by
    rw [Finset.sum_image hinj2]
    have hP : ∑ q ∈ P, term (toPair2 q) = ∑ q ∈ P,
        (extStar l k hk f (Function.update q.1.1 q.1.2 (edgeTip (q.1.1 q.1.2) q.2)) -
          extStar l k hk f q.1.1) ^ 2 := by
      apply Finset.sum_congr rfl; intro q hq
      dsimp only [term, toPair2, extStar]
      rw [← (omegaAct l k).act_mul, Equiv.swap_mul_self, (omegaAct l k).act_one, hact_eq q hq]
      ring
    rw [hP, Finset.sum_product, Finset.sum_product]
  have hener_eq : inner ℝ f (torusGen l (omegaAct l k) f) =
      (1 / 4 : ℝ) * ∑ p : (Torus l × Fin 3) × OmegaK l k, term p := by
    rw [torusGen_inner_eq_sum_hForm]
    unfold hForm
    rw [← Finset.mul_sum]
    congr 1
    exact (Fintype.sum_prod_type term).symm
  have hsub_sum : ∑ p ∈ P.image toPair1 ∪ P.image toPair2, term p ≤
      ∑ p : (Torus l × Fin 3) × OmegaK l k, term p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_union hdisj, hsum_img1, hsum_img2] at hsub_sum
  rw [hener_eq]
  linarith

lemma card_compl_SepGrid_le (l k : ℕ) (_hk1 : 1 ≤ k) :
    (Finset.univ \ SepGrid l k).card ≤ k ^ 2 * 27 * ((l + 3) ^ 3) ^ (k - 1) := by
  let N : ℕ := (l + 3) ^ 3
  have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
  let badPair : Fin k → Fin k → Finset (Grid l k) := fun i j =>
    Finset.univ.filter fun z : Grid l k => torusDist l (z i) (z j) ≤ 1
  have hsub : Finset.univ \ SepGrid l k ⊆
      (Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).biUnion fun p => badPair p.1 p.2 := by
    intro z hz
    have hnot : ¬ ∀ i j : Fin k, i ≠ j → 2 ≤ torusDist l (z i) (z j) := by
      have := (Finset.mem_sdiff.mp hz).2
      simpa [SepGrid] using this
    push Not at hnot
    obtain ⟨i, j, hij, hlt⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
  have hbad_card : ∀ i j : Fin k, i ≠ j → (badPair i j).card ≤ 27 * N ^ (k - 1) := by
    intro i j hij
    let rest : Grid l k → (Finset.univ.erase i → Torus l) := fun z r => z r.1
    have hcard_rest : Fintype.card (Finset.univ.erase i → Torus l) = N ^ (k - 1) := by
      rw [Fintype.card_fun, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, hT]
    have hfib : ∀ g : Finset.univ.erase i → Torus l,
        ((badPair i j).filter fun z => rest z = g).card ≤ 27 := by
      intro g
      let v : Torus l := g ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩⟩
      let evalI : Grid l k → Torus l := fun z => z i
      have hinj : Set.InjOn evalI ((badPair i j).filter fun z => rest z = g) := by
        intro z₁ h1 z₂ h2 heq
        have hr1 : rest z₁ = g := (Finset.mem_filter.mp h1).2
        have hr2 : rest z₂ = g := (Finset.mem_filter.mp h2).2
        funext r
        by_cases hri : r = i
        · subst hri; exact heq
        · have hrm : r ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩
          have := congr_fun (hr1.trans hr2.symm) ⟨r, hrm⟩
          exact this
      have himg : (((badPair i j).filter fun z => rest z = g).image evalI) ⊆
          Finset.univ.filter fun u : Torus l => torusDist l u v ≤ 1 := by
        intro u hu
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
        have hbad : torusDist l (z i) (z j) ≤ 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
        have hr : rest z = g := (Finset.mem_filter.mp hz).2
        have hzj : z j = v := congr_fun hr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩⟩
        rw [hzj] at hbad
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
      calc ((badPair i j).filter fun z => rest z = g).card
          = (((badPair i j).filter fun z => rest z = g).image evalI).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter fun u : Torus l => torusDist l u v ≤ 1).card :=
            Finset.card_le_card himg
        _ ≤ (2 * 1 + 1) ^ 3 := card_torusBall_le l 1 v
        _ = 27 := by norm_num
    rw [Finset.card_eq_sum_card_fiberwise (f := rest) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    calc ∑ g : Finset.univ.erase i → Torus l, ((badPair i j).filter fun z => rest z = g).card
        ≤ ∑ _g : Finset.univ.erase i → Torus l, 27 := Finset.sum_le_sum fun g _ => hfib g
      _ = N ^ (k - 1) * 27 := by rw [Finset.sum_const, Finset.card_univ, hcard_rest, smul_eq_mul]
      _ = 27 * N ^ (k - 1) := by ring
  calc (Finset.univ \ SepGrid l k).card
      ≤ ((Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).biUnion fun p => badPair p.1 p.2).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), (badPair p.1 p.2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), (27 * N ^ (k - 1)) :=
        Finset.sum_le_sum fun p hp => hbad_card p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = (Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).card * (27 * N ^ (k - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Finset.univ : Finset (Fin k × Fin k)).card * (27 * N ^ (k - 1)) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = k ^ 2 * 27 * N ^ (k - 1) := by simp [sq]; ring

end GridExtensionAndRouting

end FerroPermCmp
