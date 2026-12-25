import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadRank
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.LocalQuad
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.IdelicQuadLift

/-!
# NonSplitLift

1. Explicit weak approximation on `v^2 - D * u^2 = N'` (`weak_approx_norm_eq`):
   given a `ℚ`-solution `(v_Q, u_Q)` and integer solutions `(v_q, u_q)` mod `q^m` for every
   `q ∈ P` (for arbitrarily large `m`), produces a `ℚ`-solution `(v₀, u₀)` whose denominators
   are coprime to every `q ∈ P` and which is congruent to `(v_q, u_q)` modulo `M₁` at `q ∣ M₁`.
2. Rank-2 non-split lift (`exists_prime_lift_rank2`).
3. Rank ≥ 3 reduction to rank-2 non-split (`exists_prime_lift_rank3`).
4. Combined `exists_prime_lift_nonsplit` for all non-split `p` with `I.card ≥ 2`, `ℓ ∈ col(M)`,
   and (`N ≠ 0` or `I.card ≥ 3 ∧ M_I isotropic`).
-/

namespace PrimeQuadraticDecision

section WeakApproxNorm

/-- Elementary CRT for a finite list of pairwise coprime positive moduli in `ℤ`. -/
lemma crt_int_list :
    ∀ (L : List (ℤ × ℕ)),
      (∀ x ∈ L, 0 < x.2) →
      L.Pairwise (fun x y => Nat.Coprime x.2 y.2) →
      ∃ z : ℤ, ∀ x ∈ L, (x.2 : ℤ) ∣ (z - x.1) := by
  intro L
  induction L with
  | nil => intro _ _; exact ⟨0, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons hd tl ih =>
    intro hpos hpw
    have hhd_pos : 0 < hd.2 := hpos hd List.mem_cons_self
    have htl_pos : ∀ x ∈ tl, 0 < x.2 := fun x hx => hpos x (List.mem_cons_of_mem hd hx)
    obtain ⟨hcop_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
    obtain ⟨z_tl, hz_tl⟩ := ih htl_pos hpw_tl
    let M_tl : ℕ := (tl.map Prod.snd).prod
    have hcop_M : Nat.Coprime hd.2 M_tl := by
      dsimp [M_tl]
      have h1 : ∀ m ∈ tl.map Prod.snd, Nat.Coprime hd.2 m := by
        intro m hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        exact hcop_hd x hx
      generalize tl.map Prod.snd = ms at h1 ⊢
      induction ms with
      | nil => exact Nat.coprime_one_right hd.2
      | cons a l ihl =>
        rw [List.prod_cons]
        exact (h1 a List.mem_cons_self).mul_right (ihl fun m hm => h1 m (List.mem_cons_of_mem a hm))
    have hiscop : IsCoprime (hd.2 : ℤ) (M_tl : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_M
    obtain ⟨u, v, huv⟩ := hiscop
    let z : ℤ := z_tl + (hd.1 - z_tl) * (v * (M_tl : ℤ))
    refine ⟨z, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxtl
    · refine ⟨(x.1 - z_tl) * (-u), ?_⟩
      dsimp [z]
      linear_combination (x.1 - z_tl) * huv
    · have hdvd_M : x.2 ∣ M_tl := List.dvd_prod (List.mem_map.mpr ⟨x, hxtl, rfl⟩)
      have h1 : (x.2 : ℤ) ∣ (z - z_tl) := by
        dsimp [z]; rw [add_sub_cancel_left]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd_M) v) _
      have heq : z - x.1 = (z - z_tl) + (z_tl - x.1) := by ring
      rw [heq]; exact dvd_add h1 (hz_tl x hxtl)

/-- Vector CRT: for a list of pairwise coprime moduli and target vectors, find `z : Fin n → ℤ`. -/
lemma crt_vec_list {n : ℕ} (L : List ((Fin n → ℤ) × ℕ))
    (hpos : ∀ x ∈ L, 0 < x.2)
    (hpw : L.Pairwise (fun x y => Nat.Coprime x.2 y.2)) :
    ∃ z : Fin n → ℤ, ∀ x ∈ L, ∀ i : Fin n, (x.2 : ℤ) ∣ (z i - x.1 i) := by
  have hex : ∀ i : Fin n, ∃ zi : ℤ, ∀ x ∈ L, (x.2 : ℤ) ∣ (zi - x.1 i) := by
    intro i
    let Li : List (ℤ × ℕ) := L.map (fun x => (x.1 i, x.2))
    have hLi_pos : ∀ y ∈ Li, 0 < y.2 := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hpos x hx
    have hLi_pw : Li.Pairwise (fun a b => Nat.Coprime a.2 b.2) := by
      dsimp [Li]; rw [List.pairwise_map]; exact hpw
    obtain ⟨zi, hzi⟩ := crt_int_list Li hLi_pos hLi_pw
    exact ⟨zi, fun x hx => hzi (x.1 i, x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
  choose z hz using hex
  exact ⟨z, fun x hx i => hz i x hx⟩

/-- Explicit weak approximation for `v^2 - D * u^2 = N'` (`D` non-square in `ℚ`, `N' ≠ 0`):
given a `ℚ`-solution `(v_Q, u_Q)`, a finite list of distinct primes `P`, a modulus `M₁ > 0`
whose prime factors are in `P`, and for each `q ∈ P` a congruence target `(v_mod_q, u_mod_q)`
that lifts to solutions mod `q^m` for every `m`, produces a `ℚ`-solution `(v₀, u₀)` such that:
- `∀ q ∈ P, ¬ q ∣ v₀.den ∧ ¬ q ∣ u₀.den`,
- `∀ q ∈ P, q ∣ M₁ → ¬ q ∣ ((v₀ - v_mod) / M₁).den ∧ ¬ q ∣ ((u₀ - u_mod) / M₁).den`. -/
lemma weak_approx_norm_eq
    (D N' : ℤ) (hD_nsq : ∀ r : ℚ, r ^ 2 ≠ (D : ℚ)) (hN' : N' ≠ 0)
    (v_Q u_Q : ℚ) (hQ : v_Q ^ 2 - (D : ℚ) * u_Q ^ 2 = (N' : ℚ))
    (M₁ : ℕ) (hM₁ : 0 < M₁)
    (P : List ℕ) (hP_pr : ∀ q ∈ P, q.Prime) (hP_nd : P.Nodup)
    (v_mod u_mod : ℤ)
    (hloc : ∀ q ∈ P, ∀ m : ℕ, ∃ vq uq : ℤ,
      ((q : ℤ) ^ m) ∣ (vq ^ 2 - D * uq ^ 2 - N') ∧
      (q ∣ M₁ → ((q : ℤ) ^ (multiplicity q M₁)) ∣ (vq - v_mod) ∧
                 ((q : ℤ) ^ (multiplicity q M₁)) ∣ (uq - u_mod))) :
    ∃ v₀ u₀ : ℚ,
      v₀ ^ 2 - (D : ℚ) * u₀ ^ 2 = (N' : ℚ) ∧
      (∀ q ∈ P, ¬ q ∣ v₀.den ∧ ¬ q ∣ u₀.den) ∧
      (∀ q : ℕ, q.Prime → q ∣ M₁ → q ∈ P →
        ¬ q ∣ ((v₀ - (v_mod : ℚ)) / (M₁ : ℚ)).den ∧
        ¬ q ∣ ((u₀ - (u_mod : ℚ)) / (M₁ : ℚ)).den) := by
  have hD_ne : D ≠ 0 := fun h0 => hD_nsq 0 (by simp [h0])
  let B : ℕ := v_Q.den * u_Q.den
  have hB_pos : 0 < B := Nat.mul_pos v_Q.pos u_Q.pos
  let yv : ℤ := v_Q.num * (u_Q.den : ℤ)
  let yu : ℤ := u_Q.num * (v_Q.den : ℤ)
  have hyv : (yv : ℚ) = (B : ℚ) * v_Q := by
    dsimp [yv, B]; push_cast
    have h1 := Rat.mul_den_eq_num v_Q
    linear_combination -(u_Q.den : ℚ) * h1
  have hyu : (yu : ℚ) = (B : ℚ) * u_Q := by
    dsimp [yu, B]; push_cast
    have h1 := Rat.mul_den_eq_num u_Q
    linear_combination -(v_Q.den : ℚ) * h1
  have hy_norm : yv ^ 2 - D * yu ^ 2 = (B : ℤ) ^ 2 * N' := by
    apply Int.cast_injective (α := ℚ); push_cast
    rw [hyv, hyu]; linear_combination (B : ℚ) ^ 2 * hQ
  let K_nz : ℕ := (4 * D * (B : ℤ) ^ 2 * N').natAbs
  have hK_pos : 0 < K_nz := Int.natAbs_pos.mpr (by
    have hB0 : (B : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hD_ne) (pow_ne_zero 2 hB0)) hN')
  -- Choose (rq, sq, vq, uq, eq, mq) for each q ∈ P
  have hchoice : ∀ q ∈ P, ∃ (rq sq vq uq : ℤ) (eq mq : ℕ),
      eq + multiplicity q M₁ + multiplicity q B + 2 ≤ mq ∧
      ¬ ((q : ℤ) ^ (eq + 1)) ∣ (rq ^ 2 - D * sq ^ 2) ∧
      ((q : ℤ) ^ mq) ∣ (((rq ^ 2 + D * sq ^ 2) * yv + 2 * D * rq * sq * yu) - (B : ℤ) * vq * (rq ^ 2 - D * sq ^ 2)) ∧
      ((q : ℤ) ^ mq) ∣ ((2 * rq * sq * yv + (rq ^ 2 + D * sq ^ 2) * yu) - (B : ℤ) * uq * (rq ^ 2 - D * sq ^ 2)) ∧
      (q ∣ M₁ → ((q : ℤ) ^ (multiplicity q M₁)) ∣ (vq - v_mod) ∧
                 ((q : ℤ) ^ (multiplicity q M₁)) ∣ (uq - u_mod)) := by
    intro q hqP
    have hq : q.Prime := hP_pr q hqP
    have : Fact q.Prime := ⟨hq⟩
    let eq : ℕ := multiplicity q K_nz
    let mq : ℕ := eq + multiplicity q M₁ + multiplicity q B + 2
    obtain ⟨vq, uq, hfq, hmodq⟩ := hloc q hqP mq
    let r1 : ℤ := (B : ℤ) * vq + yv
    let s1 : ℤ := (B : ℤ) * uq - yu
    let r2 : ℤ := D * ((B : ℤ) * uq + yu)
    let s2 : ℤ := (B : ℤ) * vq - yv
    have hsum_den : D * (r1 ^ 2 - D * s1 ^ 2) - (r2 ^ 2 - D * s2 ^ 2) =
        2 * D * (B : ℤ) ^ 2 * (vq ^ 2 - D * uq ^ 2 - N') + 4 * D * (B : ℤ) ^ 2 * N' := by
      dsimp [r1, s1, r2, s2]; linear_combination 2 * D * hy_norm
    have hndvd_K : ¬ ((q : ℤ) ^ (eq + 1)) ∣ (4 * D * (B : ℤ) ^ 2 * N') := by
      intro hd
      have hnat : q ^ (eq + 1) ∣ K_nz := by
        rw [← Int.natCast_dvd_natCast]; exact Int.dvd_natAbs.mpr hd
      have hle : eq + 1 ≤ multiplicity q K_nz := (padicValNat_dvd_iff_le hK_pos.ne').mp hnat
      dsimp only [eq] at hle; omega
    have hor : ¬ ((q : ℤ) ^ (eq + 1)) ∣ (r1 ^ 2 - D * s1 ^ 2) ∨
               ¬ ((q : ℤ) ^ (eq + 1)) ∣ (r2 ^ 2 - D * s2 ^ 2) := by
      by_contra hboth; push Not at hboth
      apply hndvd_K
      have hd1 : ((q : ℤ) ^ (eq + 1)) ∣ (D * (r1 ^ 2 - D * s1 ^ 2) - (r2 ^ 2 - D * s2 ^ 2)) :=
        dvd_sub (dvd_mul_of_dvd_right hboth.1 D) hboth.2
      have hd2 : ((q : ℤ) ^ (eq + 1)) ∣ (2 * D * (B : ℤ) ^ 2 * (vq ^ 2 - D * uq ^ 2 - N')) :=
        dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hfq) _
      have heq : 4 * D * (B : ℤ) ^ 2 * N' =
          (D * (r1 ^ 2 - D * s1 ^ 2) - (r2 ^ 2 - D * s2 ^ 2)) -
          2 * D * (B : ℤ) ^ 2 * (vq ^ 2 - D * uq ^ 2 - N') := by linarith [hsum_den]
      rw [heq]; exact dvd_sub hd1 hd2
    rcases hor with h1 | h2
    · refine ⟨r1, s1, vq, uq, eq, mq, le_rfl, h1, ?_, ?_, hmodq⟩
      · have hid : ((r1 ^ 2 + D * s1 ^ 2) * yv + 2 * D * r1 * s1 * yu) - (B : ℤ) * vq * (r1 ^ 2 - D * s1 ^ 2) =
            -(B : ℤ) ^ 2 * ((B : ℤ) * vq + yv) * (vq ^ 2 - D * uq ^ 2 - N') := by
          dsimp [r1, s1]; linear_combination ((B : ℤ) * vq + yv) * hy_norm
        rw [hid]; exact dvd_mul_of_dvd_right hfq _
      · have hid : (2 * r1 * s1 * yv + (r1 ^ 2 + D * s1 ^ 2) * yu) - (B : ℤ) * uq * (r1 ^ 2 - D * s1 ^ 2) =
            -(B : ℤ) ^ 2 * ((B : ℤ) * uq - yu) * (vq ^ 2 - D * uq ^ 2 - N') := by
          dsimp [r1, s1]; linear_combination ((B : ℤ) * uq - yu) * hy_norm
        rw [hid]; exact dvd_mul_of_dvd_right hfq _
    · refine ⟨r2, s2, vq, uq, eq, mq, le_rfl, h2, ?_, ?_, hmodq⟩
      · have hid : ((r2 ^ 2 + D * s2 ^ 2) * yv + 2 * D * r2 * s2 * yu) - (B : ℤ) * vq * (r2 ^ 2 - D * s2 ^ 2) =
            D * (B : ℤ) ^ 2 * ((B : ℤ) * vq - yv) * (vq ^ 2 - D * uq ^ 2 - N') := by
          dsimp [r2, s2]; linear_combination -D * ((B : ℤ) * vq - yv) * hy_norm
        rw [hid]; exact dvd_mul_of_dvd_right hfq _
      · have hid : (2 * r2 * s2 * yv + (r2 ^ 2 + D * s2 ^ 2) * yu) - (B : ℤ) * uq * (r2 ^ 2 - D * s2 ^ 2) =
            D * (B : ℤ) ^ 2 * ((B : ℤ) * uq + yu) * (vq ^ 2 - D * uq ^ 2 - N') := by
          dsimp [r2, s2]; linear_combination -D * ((B : ℤ) * uq + yu) * hy_norm
        rw [hid]; exact dvd_mul_of_dvd_right hfq _
  -- Build CRT list over P
  classical
  let data : ℕ → (ℤ × ℤ × ℤ × ℤ × ℕ × ℕ) := fun q =>
    if hq : q ∈ P then
      let h := hchoice q hq
      (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
       h.choose_spec.choose_spec.choose_spec.choose,
       h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
       h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose)
    else (0, 0, 0, 0, 0, 1)
  have hdata_spec : ∀ q (hq : q ∈ P),
      let d := data q
      let rq := d.1; let sq := d.2.1; let vq := d.2.2.1; let uq := d.2.2.2.1
      let eq := d.2.2.2.2.1; let mq := d.2.2.2.2.2
      eq + multiplicity q M₁ + multiplicity q B + 2 ≤ mq ∧
      ¬ ((q : ℤ) ^ (eq + 1)) ∣ (rq ^ 2 - D * sq ^ 2) ∧
      ((q : ℤ) ^ mq) ∣ (((rq ^ 2 + D * sq ^ 2) * yv + 2 * D * rq * sq * yu) - (B : ℤ) * vq * (rq ^ 2 - D * sq ^ 2)) ∧
      ((q : ℤ) ^ mq) ∣ ((2 * rq * sq * yv + (rq ^ 2 + D * sq ^ 2) * yu) - (B : ℤ) * uq * (rq ^ 2 - D * sq ^ 2)) ∧
      (q ∣ M₁ → ((q : ℤ) ^ (multiplicity q M₁)) ∣ (vq - v_mod) ∧
                 ((q : ℤ) ^ (multiplicity q M₁)) ∣ (uq - u_mod)) := by
    intro q hq
    simp only [data, hq, ↓reduceDIte]
    exact (hchoice q hq).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let L_r : List (ℤ × ℕ) := P.map (fun q => ((data q).1, q ^ (data q).2.2.2.2.2))
  let L_s : List (ℤ × ℕ) := P.map (fun q => ((data q).2.1, q ^ (data q).2.2.2.2.2))
  have hLr_pos : ∀ x ∈ L_r, 0 < x.2 := by
    intro x hx; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact pow_pos (hP_pr q hq).pos _
  have hLs_pos : ∀ x ∈ L_s, 0 < x.2 := by
    intro x hx; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact pow_pos (hP_pr q hq).pos _
  have hpw_mod : ∀ (f : ℕ → ℤ), (P.map (fun q => (f q, q ^ (data q).2.2.2.2.2))).Pairwise
      (fun a b => Nat.Coprime a.2 b.2) := by
    intro f; rw [List.pairwise_map]
    have hsub : ∀ l : List ℕ, l.Nodup → (∀ q ∈ l, q.Prime) →
        l.Pairwise (fun q1 q2 => Nat.Coprime (q1 ^ (data q1).2.2.2.2.2) (q2 ^ (data q2).2.2.2.2.2)) := by
      intro l hnd hpr; induction l with
      | nil => exact List.Pairwise.nil
      | cons a tl ih =>
        obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
        refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih htl_nd (fun q hq => hpr q (List.mem_cons_of_mem a hq))⟩
        have hne : a ≠ b := fun h => ha_not (h ▸ hb)
        have hcop : Nat.Coprime a b :=
          ((Nat.coprime_primes (hpr a List.mem_cons_self) (hpr b (List.mem_cons_of_mem a hb))).mpr hne)
        exact (hcop.pow_left _).pow_right _
    exact hsub P hP_nd hP_pr
  obtain ⟨r, hr_crt⟩ := crt_int_list L_r hLr_pos (hpw_mod fun q => (data q).1)
  obtain ⟨s, hs_crt⟩ := crt_int_list L_s hLs_pos (hpw_mod fun q => (data q).2.1)
  -- Make sure (r, s) ≠ (0, 0) (if r = 0 ∧ s = 0, shift r by ∏ q^mq)
  let M_all : ℕ := (P.map (fun q => q ^ (data q).2.2.2.2.2)).prod
  have hMall_pos : 0 < M_all := by
    apply List.prod_pos; intro m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact pow_pos (hP_pr q hq).pos _
  let r' : ℤ := if r = 0 ∧ s = 0 then (M_all : ℤ) else r
  have hrs_ne : r' ≠ 0 ∨ s ≠ 0 := by
    dsimp [r']; split_ifs with h0
    · left; exact Nat.cast_ne_zero.mpr hMall_pos.ne'
    · exact not_and_or.mp h0
  have hr'_crt : ∀ q ∈ P, ((q : ℤ) ^ (data q).2.2.2.2.2) ∣ (r' - (data q).1) := by
    intro q hq
    have h1 : ((q : ℤ) ^ (data q).2.2.2.2.2) ∣ (r - (data q).1) := by
      have := hr_crt ((data q).1, q ^ (data q).2.2.2.2.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
      simpa using this
    dsimp [r']; split_ifs with h0
    · have hdvd : ((q : ℤ) ^ (data q).2.2.2.2.2) ∣ (M_all : ℤ) :=
        Int.natCast_dvd_natCast.mpr (List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩))
      rw [h0.1, zero_sub] at h1
      have : (M_all : ℤ) - (data q).1 = (M_all : ℤ) + -(data q).1 := by ring
      rw [this]; exact dvd_add hdvd h1
    · exact h1
  have hs_crt' : ∀ q ∈ P, ((q : ℤ) ^ (data q).2.2.2.2.2) ∣ (s - (data q).2.1) := by
    intro q hq
    have := hs_crt ((data q).2.1, q ^ (data q).2.2.2.2.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simpa using this
  have hden_ne : (r' : ℚ) ^ 2 - (D : ℚ) * (s : ℚ) ^ 2 ≠ 0 := by
    intro h0
    rcases eq_or_ne (s : ℚ) 0 with hs0 | hs0
    · rw [hs0] at h0; simp at h0
      have hr0 : r' = 0 := by exact_mod_cast h0
      have hs0' : s = 0 := by exact_mod_cast hs0
      rcases hrs_ne with h | h <;> contradiction
    · apply hD_nsq ((r' : ℚ) / (s : ℚ))
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0)]
      linarith
  let den_rs : ℤ := r' ^ 2 - D * s ^ 2
  have hden_rs_ne : den_rs ≠ 0 := fun h0 => hden_ne (by exact_mod_cast h0)
  let num_v : ℤ := (r' ^ 2 + D * s ^ 2) * yv + 2 * D * r' * s * yu
  let num_u : ℤ := 2 * r' * s * yv + (r' ^ 2 + D * s ^ 2) * yu
  let v₀ : ℚ := (num_v : ℚ) / ((B : ℚ) * (den_rs : ℚ))
  let u₀ : ℚ := (num_u : ℚ) / ((B : ℚ) * (den_rs : ℚ))
  have hB_neQ : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hden_neQ : (den_rs : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_rs_ne
  have hvu₀ : v₀ ^ 2 - (D : ℚ) * u₀ ^ 2 = (N' : ℚ) := by
    dsimp [v₀, u₀]
    rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, div_eq_iff (pow_ne_zero 2 (mul_ne_zero hB_neQ hden_neQ))]
    have hid : num_v ^ 2 - D * num_u ^ 2 = (B : ℤ) ^ 2 * den_rs ^ 2 * N' := by
      dsimp [num_v, num_u, den_rs]; linear_combination (r' ^ 2 - D * s ^ 2) ^ 2 * hy_norm
    have hidQ := congrArg (Int.cast (R := ℚ)) hid
    push_cast at hidQ; linarith
  -- Helper: if (q : ℤ)^k ∣ (a - b * c) and ¬ (q : ℤ)^(e + 1) ∣ c with k ≥ e + d + 1 and q^d ∣ c_extra, etc.
  -- More directly: for any prime q, if a, b ∈ ℤ, b ≠ 0, and q^a_exp ∣ b → q^a_exp ∣ a, then ¬ q ∣ ((a : ℚ) / (b : ℚ)).den!
  have hndvd_den : ∀ (q : ℕ) (hq : q.Prime) (a b : ℤ) (hb : b ≠ 0),
      ((q : ℤ) ^ (multiplicity q b.natAbs)) ∣ a → ¬ q ∣ ((a : ℚ) / (b : ℚ)).den := by
    intro q hq a b hb hda hqd
    have : Fact q.Prime := ⟨hq⟩
    let e := multiplicity q b.natAbs
    have hb_dvd : (q : ℤ) ^ e ∣ b := Int.dvd_natAbs.mp (by exact_mod_cast pow_multiplicity_dvd q b.natAbs)
    obtain ⟨a', ha'⟩ := hda
    obtain ⟨b', hb'⟩ := hb_dvd
    have hqb'_ndvd : ¬ (q : ℤ) ∣ b' := by
      intro hd; obtain ⟨k, hk⟩ := hd
      have h1 : q ^ (e + 1) ∣ b.natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_pow]; apply Int.dvd_natAbs.mpr
        refine ⟨k, ?_⟩; rw [hb', hk, pow_succ]; ring
      have h2 : e + 1 ≤ multiplicity q b.natAbs := (padicValNat_dvd_iff_le (Int.natAbs_pos.mpr hb).ne').mp h1
      dsimp only [e] at h2; omega
    have hb'_ne : (b' : ℚ) ≠ 0 := by
      intro h0; apply hb
      have hb'0 : b' = 0 := by exact_mod_cast h0
      rw [hb', hb'0, mul_zero]
    have hfrac : (a : ℚ) / (b : ℚ) = (a' : ℚ) / (b' : ℚ) := by
      have hqe0 : ((q : ℚ) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hq.ne_zero)
      have haQ : (a : ℚ) = (q : ℚ) ^ e * (a' : ℚ) := by exact_mod_cast ha'
      have hbQ : (b : ℚ) = (q : ℚ) ^ e * (b' : ℚ) := by exact_mod_cast hb'
      rw [haQ, hbQ]; field_simp [hqe0, hb'_ne]
    let x : ℚ := (a : ℚ) / (b : ℚ)
    have hmul : (x.num : ℤ) * b' = a' * (x.den : ℤ) := by
      apply Int.cast_injective (α := ℚ); push_cast
      have h1 : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
      have h2 : x * (b' : ℚ) = (a' : ℚ) := by dsimp [x]; rw [hfrac, div_mul_cancel₀ _ hb'_ne]
      linear_combination (b' : ℚ) * h1.symm + (x.den : ℚ) * h2
    have hq_dvd_lhs : (q : ℤ) ∣ (x.num : ℤ) * b' := by
      rw [hmul]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqd) a'
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hq_dvd_lhs with hq_num | hq_b'
    · have h1 : q ∣ Nat.gcd x.num.natAbs x.den :=
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hq_num)) hqd
      rw [x.reduced] at h1; exact hq.not_dvd_one h1
    · exact hqb'_ndvd hq_b'
  -- Check divisibilities at every q ∈ P
  have hq_props : ∀ q (hqP : q ∈ P),
      let hq := hP_pr q hqP
      let d := data q
      let eq := d.2.2.2.2.1; let mq := d.2.2.2.2.2
      let vq := d.2.2.1; let uq := d.2.2.2.1
      multiplicity q ((B : ℤ) * den_rs).natAbs ≤ multiplicity q B + eq ∧
      ((q : ℤ) ^ mq) ∣ (num_v - (B : ℤ) * vq * den_rs) ∧
      ((q : ℤ) ^ mq) ∣ (num_u - (B : ℤ) * uq * den_rs) := by
    intro q hqP
    have hq : q.Prime := hP_pr q hqP
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨hmq_ge, hnd_den, hdv_q, hdu_q, _⟩ := hdata_spec q hqP
    let rq := (data q).1; let sq := (data q).2.1
    let vq := (data q).2.2.1; let uq := (data q).2.2.2.1
    let eq := (data q).2.2.2.2.1; let mq := (data q).2.2.2.2.2
    have hr_c : ((q : ℤ) ^ mq) ∣ (r' - rq) := hr'_crt q hqP
    have hs_c : ((q : ℤ) ^ mq) ∣ (s - sq) := hs_crt' q hqP
    have hden_c : ((q : ℤ) ^ mq) ∣ (den_rs - (rq ^ 2 - D * sq ^ 2)) := by
      have hid : den_rs - (rq ^ 2 - D * sq ^ 2) = (r' + rq) * (r' - rq) - D * (s + sq) * (s - sq) := by
        dsimp [den_rs]; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hr_c _) (dvd_mul_of_dvd_right hs_c _)
    have hnd_den_rs : ¬ ((q : ℤ) ^ (eq + 1)) ∣ den_rs := by
      intro hd; apply hnd_den
      have h1 : rq ^ 2 - D * sq ^ 2 = den_rs - (den_rs - (rq ^ 2 - D * sq ^ 2)) := by ring
      rw [h1]; exact dvd_sub hd (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hden_c)
    have hmult_den : multiplicity q den_rs.natAbs ≤ eq := by
      by_contra hgt; push Not at hgt
      apply hnd_den_rs
      have h1 : q ^ (eq + 1) ∣ den_rs.natAbs := (padicValNat_dvd_iff_le (Int.natAbs_pos.mpr hden_rs_ne).ne').mpr hgt
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h1)
    have hmult_Bden : multiplicity q ((B : ℤ) * den_rs).natAbs ≤ multiplicity q B + eq := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, padicValNat.mul hB_pos.ne' (Int.natAbs_pos.mpr hden_rs_ne).ne']
      omega
    have hnum_v_c : ((q : ℤ) ^ mq) ∣ (num_v - ((rq ^ 2 + D * sq ^ 2) * yv + 2 * D * rq * sq * yu)) := by
      have hid : num_v - ((rq ^ 2 + D * sq ^ 2) * yv + 2 * D * rq * sq * yu) =
          ((r' + rq) * yv + 2 * D * s * yu) * (r' - rq) +
          (D * (s + sq) * yv + 2 * D * rq * yu) * (s - sq) := by dsimp [num_v]; ring
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hr_c _) (dvd_mul_of_dvd_right hs_c _)
    have hnum_u_c : ((q : ℤ) ^ mq) ∣ (num_u - (2 * rq * sq * yv + (rq ^ 2 + D * sq ^ 2) * yu)) := by
      have hid : num_u - (2 * rq * sq * yv + (rq ^ 2 + D * sq ^ 2) * yu) =
          (2 * s * yv + (r' + rq) * yu) * (r' - rq) +
          (2 * rq * yv + D * (s + sq) * yu) * (s - sq) := by dsimp [num_u]; ring
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hr_c _) (dvd_mul_of_dvd_right hs_c _)
    refine ⟨hmult_Bden, ?_, ?_⟩
    · have heq : num_v - (B : ℤ) * vq * den_rs =
          (num_v - ((rq ^ 2 + D * sq ^ 2) * yv + 2 * D * rq * sq * yu)) +
          (((rq ^ 2 + D * sq ^ 2) * yv + 2 * D * rq * sq * yu) - (B : ℤ) * vq * (rq ^ 2 - D * sq ^ 2)) -
          (B : ℤ) * vq * (den_rs - (rq ^ 2 - D * sq ^ 2)) := by ring
      rw [heq]; exact dvd_sub (dvd_add hnum_v_c hdv_q) (dvd_mul_of_dvd_right hden_c _)
    · have heq : num_u - (B : ℤ) * uq * den_rs =
          (num_u - (2 * rq * sq * yv + (rq ^ 2 + D * sq ^ 2) * yu)) +
          ((2 * rq * sq * yv + (rq ^ 2 + D * sq ^ 2) * yu) - (B : ℤ) * uq * (rq ^ 2 - D * sq ^ 2)) -
          (B : ℤ) * uq * (den_rs - (rq ^ 2 - D * sq ^ 2)) := by ring
      rw [heq]; exact dvd_sub (dvd_add hnum_u_c hdu_q) (dvd_mul_of_dvd_right hden_c _)
  refine ⟨v₀, u₀, hvu₀, ?_, ?_⟩
  · intro q hqP
    have hq : q.Prime := hP_pr q hqP
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨hmult_Bden, hdv, hdu⟩ := hq_props q hqP
    obtain ⟨hmq_ge, _, _, _, _⟩ := hdata_spec q hqP
    have hBden_ne : (B : ℤ) * den_rs ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hB_pos.ne') hden_rs_ne
    have hpow_Bden : ((q : ℤ) ^ (multiplicity q ((B : ℤ) * den_rs).natAbs)) ∣ ((B : ℤ) * den_rs) :=
      Int.dvd_natAbs.mp (by exact_mod_cast pow_multiplicity_dvd q ((B : ℤ) * den_rs).natAbs)
    have hv₀_eq : v₀ = (num_v : ℚ) / (((B : ℤ) * den_rs : ℤ) : ℚ) := by dsimp [v₀]; push_cast; rfl
    have hu₀_eq : u₀ = (num_u : ℚ) / (((B : ℤ) * den_rs : ℤ) : ℚ) := by dsimp [u₀]; push_cast; rfl
    constructor
    · rw [hv₀_eq]; apply hndvd_den q hq num_v ((B : ℤ) * den_rs) hBden_ne
      have heq : num_v = (num_v - (B : ℤ) * (data q).2.2.1 * den_rs) + (data q).2.2.1 * ((B : ℤ) * den_rs) := by ring
      rw [heq]
      exact dvd_add (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hdv) (dvd_mul_of_dvd_right hpow_Bden _)
    · rw [hu₀_eq]; apply hndvd_den q hq num_u ((B : ℤ) * den_rs) hBden_ne
      have heq : num_u = (num_u - (B : ℤ) * (data q).2.2.2.1 * den_rs) + (data q).2.2.2.1 * ((B : ℤ) * den_rs) := by ring
      rw [heq]
      exact dvd_add (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hdu) (dvd_mul_of_dvd_right hpow_Bden _)
  · intro q hq hqM1 hqP
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨hmult_Bden, hdv, hdu⟩ := hq_props q hqP
    obtain ⟨hmq_ge, _, _, _, hmodq⟩ := hdata_spec q hqP
    obtain ⟨hv_m, hu_m⟩ := hmodq hqM1
    have hBden_ne : (B : ℤ) * den_rs ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hB_pos.ne') hden_rs_ne
    have hM1Bden_ne : (M₁ : ℤ) * ((B : ℤ) * den_rs) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hM₁.ne') hBden_ne
    have hmult_tot : multiplicity q ((M₁ : ℤ) * ((B : ℤ) * den_rs)).natAbs =
        multiplicity q M₁ + multiplicity q ((B : ℤ) * den_rs).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, padicValNat.mul hM₁.ne' (Int.natAbs_pos.mpr hBden_ne).ne']
    have hpow_Bden : ((q : ℤ) ^ (multiplicity q ((B : ℤ) * den_rs).natAbs)) ∣ ((B : ℤ) * den_rs) :=
      Int.dvd_natAbs.mp (by exact_mod_cast pow_multiplicity_dvd q ((B : ℤ) * den_rs).natAbs)
    have hM1_neQ : (M₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
    constructor
    · have heq : (v₀ - (v_mod : ℚ)) / (M₁ : ℚ) =
          ((num_v - (v_mod : ℤ) * ((B : ℤ) * den_rs) : ℤ) : ℚ) / (((M₁ : ℤ) * ((B : ℤ) * den_rs) : ℤ) : ℚ) := by
        dsimp [v₀]; push_cast; field_simp [hB_neQ, hden_neQ, hM1_neQ]
      rw [heq]; apply hndvd_den q hq _ _ hM1Bden_ne
      rw [hmult_tot]
      have hsplit : num_v - v_mod * ((B : ℤ) * den_rs) =
          (num_v - (B : ℤ) * (data q).2.2.1 * den_rs) +
          ((data q).2.2.1 - v_mod) * ((B : ℤ) * den_rs) := by ring
      rw [hsplit]
      exact dvd_add (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hdv)
        (by rw [pow_add]; exact mul_dvd_mul hv_m hpow_Bden)
    · have heq : (u₀ - (u_mod : ℚ)) / (M₁ : ℚ) =
          ((num_u - (u_mod : ℤ) * ((B : ℤ) * den_rs) : ℤ) : ℚ) / (((M₁ : ℤ) * ((B : ℤ) * den_rs) : ℤ) : ℚ) := by
        dsimp [u₀]; push_cast; field_simp [hB_neQ, hden_neQ, hM1_neQ]
      rw [heq]; apply hndvd_den q hq _ _ hM1Bden_ne
      rw [hmult_tot]
      have hsplit : num_u - u_mod * ((B : ℤ) * den_rs) =
          (num_u - (B : ℤ) * (data q).2.2.2.1 * den_rs) +
          ((data q).2.2.2.1 - u_mod) * ((B : ℤ) * den_rs) := by ring
      rw [hsplit]
      exact dvd_add (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hdu)
        (by rw [pow_add]; exact mul_dvd_mul hu_m hpow_Bden)

end WeakApproxNorm

section Conic2Lift

/-- Lifting a non-split 2-variable integer conic
`a * s^2 + 2 * b * s * t + c * t^2 + 2 * d₁ * s + 2 * d₂ * t + 2 * f₀ = 0`
(`a ≠ 0`, `D = b^2 - a * c` non-square in `ℚ`, `N_c ≠ 0`) to a single new odd prime `q > N_bound`
satisfying all Kummer conditions in `F`. -/
theorem exists_prime_lift_conic2
    (a b c d₁ d₂ f₀ : ℤ) (ha : a ≠ 0)
    (hD_nsq : ∀ r : ℚ, r ^ 2 ≠ ((b ^ 2 - a * c : ℤ) : ℚ))
    (hNc : (b ^ 2 - a * c) ^ 2 * (d₁ ^ 2 - 2 * a * f₀) - (b ^ 2 - a * c) * (a * d₂ - b * d₁) ^ 2 ≠ 0)
    (s_Q t_Q : ℚ)
    (hQ : (a : ℚ) * s_Q ^ 2 + 2 * (b : ℚ) * s_Q * t_Q + (c : ℚ) * t_Q ^ 2 +
      2 * (d₁ : ℚ) * s_Q + 2 * (d₂ : ℚ) * t_Q + 2 * (f₀ : ℚ) = 0)
    (SList : List ℕ) (hSList : ∀ p ∈ SList, p.Prime ∧ Odd p)
    (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ SList)
    (hloc : ∀ q : ℕ, q.Prime → q ∉ SList →
      q ∣ (2 * (b ^ 2 - a * c).natAbs *
        ((b ^ 2 - a * c) ^ 2 * (d₁ ^ 2 - 2 * a * f₀) - (b ^ 2 - a * c) * (a * d₂ - b * d₁) ^ 2).natAbs *
        a.natAbs * (F.map Prod.fst).prod) →
      ∀ m : ℕ, ∃ s t : ℤ,
        ((q : ℤ) ^ m) ∣ (a * s ^ 2 + 2 * b * s * t + c * t ^ 2 + 2 * d₁ * s + 2 * d₂ * t + 2 * f₀))
    (N_bound : ℕ) :
    ∃ (q : ℕ) (s t : ℚ),
      q.Prime ∧ Odd q ∧ N_bound < q ∧
      (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) ∧
      (a : ℚ) * s ^ 2 + 2 * (b : ℚ) * s * t + (c : ℚ) * t ^ 2 +
        2 * (d₁ : ℚ) * s + 2 * (d₂ : ℚ) * t + 2 * (f₀ : ℚ) = 0 ∧
      let L' := Algebra.adjoin ℤ ((fun p : ℕ => (p : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))
      s ∈ L' ∧ t ∈ L' := by
  classical
  let D : ℤ := b ^ 2 - a * c
  let N_c : ℤ := D ^ 2 * (d₁ ^ 2 - 2 * a * f₀) - D * (a * d₂ - b * d₁) ^ 2
  have hD_ne : D ≠ 0 := fun h0 => hD_nsq 0 (by simp [D, h0])
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_ne
  have hNc_pos : 0 < N_c.natAbs := Int.natAbs_pos.mpr hNc
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  let inS : ℕ → Bool := fun p => decide (p ∈ SList)
  let S_set : Set ℕ := (SList.toFinset : Set ℕ)
  have hinS : ∀ p, inS p = true ↔ p ∈ S_set := fun p => by simp [inS, S_set]
  have hSpr : ∀ p ∈ S_set, p.Prime := fun p hp => (hSList p (List.mem_toFinset.mp hp)).1
  let M₁ : ℕ := nonSPart inS (a.natAbs * D.natAbs)
  have hM₁_pos : 0 < M₁ := nonSPart_pos inS _
  have hM₁_dvd : M₁ ∣ a.natAbs * D.natAbs := nonSPart_dvd inS (Nat.mul_pos ha_pos hD_pos).ne'
  have hM₁_cop : ∀ p ∈ S_set, Nat.Coprime M₁ p := nonSPart_coprime hinS hSpr _
  let u_S : ℕ := (a.natAbs * D.natAbs) / M₁
  have huS_mul : M₁ * u_S = a.natAbs * D.natAbs := Nat.mul_div_cancel' hM₁_dvd
  have huS_pos : 0 < u_S := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos ha_pos hD_pos) hM₁_dvd) hM₁_pos
  have huS_S : ∀ p : ℕ, p.Prime → p ∣ u_S → p ∈ S_set :=
    nonSPart_quot_inS hinS hSpr (Nat.mul_pos ha_pos hD_pos).ne'
  let B_big : ℕ := 2 * D.natAbs * N_c.natAbs * a.natAbs * (F.map Prod.fst).prod
  have hF_prod_pos : 0 < (F.map Prod.fst).prod := by
    apply List.prod_pos; intro p hp
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hp; exact (hF pr hpr).1.pos
  have hBbig_pos : 0 < B_big := by positivity
  let M_all_big : ℕ := 2 * D.natAbs * N_c.natAbs * M₁ * (F.map Prod.fst).prod
  have hM1_dvd_Bbig : M₁ ∣ B_big := by
    have h1 : a.natAbs * D.natAbs ∣ B_big :=
      ⟨2 * N_c.natAbs * (F.map Prod.fst).prod, by dsimp [B_big]; ring⟩
    exact dvd_trans hM₁_dvd h1
  let P_fin : Finset ℕ := B_big.primeFactors.filter (fun q => q ∉ SList)
  let P : List ℕ := P_fin.toList
  have hP_nd : P.Nodup := Finset.nodup_toList P_fin
  have hP_mem : ∀ q, q ∈ P ↔ q.Prime ∧ q ∣ B_big ∧ q ∉ SList := fun q => by
    simp only [P, P_fin, Finset.mem_toList, Finset.mem_filter, Nat.mem_primeFactors, ne_eq,
      hBbig_pos.ne', not_false_eq_true, and_true, and_assoc]
  have hP_pr : ∀ q ∈ P, q.Prime := fun q hq => ((hP_mem q).mp hq).1
  -- Key algebraic identity for the conic
  let g_int : ℤ → ℤ → ℤ := fun s t => a * s ^ 2 + 2 * b * s * t + c * t ^ 2 + 2 * d₁ * s + 2 * d₂ * t + 2 * f₀
  have hsq_id : ∀ s t : ℤ,
      (D * (a * s + b * t + d₁)) ^ 2 - D * (-D * t + (a * d₂ - b * d₁)) ^ 2 =
        a * D ^ 2 * g_int s t + N_c := fun s t => by dsimp [D, N_c, g_int]; ring
  -- Pick a fixed local solution (s_q, t_q) for each q ∣ M₁ (with high enough precision to lift smoothly)
  have hlift_q : ∀ q ∈ P, ∃ (sq0 tq0 : ℤ),
      ∀ m : ℕ, ∃ s t : ℤ,
        ((q : ℤ) ^ m) ∣ g_int s t ∧
        ((q : ℤ) ^ (multiplicity q M₁)) ∣ (s - sq0) ∧
        ((q : ℤ) ^ (multiplicity q M₁)) ∣ (t - tq0) := by
    intro q hqP
    obtain ⟨hq, hqB, hqS⟩ := (hP_mem q).mp hqP
    have : Fact q.Prime := ⟨hq⟩
    let kq : ℕ := max (multiplicity q N_c.natAbs) (multiplicity q M₁)
    obtain ⟨sq0, tq0, hg0⟩ := hloc q hq hqS hqB (2 * (kq + 1) + 1)
    refine ⟨sq0, tq0, ?_⟩
    -- At least one gradient component is not divisible by q^(kq + 1)
    have hnd_Nc : ¬ ((q : ℤ) ^ (kq + 1)) ∣ N_c := by
      intro hd
      have hnat : q ^ (kq + 1) ∣ N_c.natAbs := by
        rw [← Int.natCast_dvd_natCast]; exact Int.dvd_natAbs.mpr hd
      have hle : kq + 1 ≤ multiplicity q N_c.natAbs := (padicValNat_dvd_iff_le hNc_pos.ne').mp hnat
      have : multiplicity q N_c.natAbs ≤ kq := le_max_left _ _
      omega
    have hgrad : ¬ ((q : ℤ) ^ (kq + 1)) ∣ (a * sq0 + b * tq0 + d₁) ∨
                 ¬ ((q : ℤ) ^ (kq + 1)) ∣ (b * sq0 + c * tq0 + d₂) := by
      by_contra hboth; push Not at hboth
      apply hnd_Nc
      have hv_d : ((q : ℤ) ^ (kq + 1)) ∣ (D * (a * sq0 + b * tq0 + d₁)) :=
        dvd_mul_of_dvd_right hboth.1 D
      have hu_eq : -D * tq0 + (a * d₂ - b * d₁) =
          a * (b * sq0 + c * tq0 + d₂) - b * (a * sq0 + b * tq0 + d₁) := by dsimp [D]; ring
      have hu_d : ((q : ℤ) ^ (kq + 1)) ∣ (-D * tq0 + (a * d₂ - b * d₁)) := by
        rw [hu_eq]; exact dvd_sub (dvd_mul_of_dvd_right hboth.2 a) (dvd_mul_of_dvd_right hboth.1 b)
      have hsq_d : ((q : ℤ) ^ (kq + 1)) ∣ ((D * (a * sq0 + b * tq0 + d₁)) ^ 2 - D * (-D * tq0 + (a * d₂ - b * d₁)) ^ 2) :=
        dvd_sub (dvd_pow hv_d (by decide)) (dvd_mul_of_dvd_right (dvd_pow hu_d (by decide)) D)
      have hg_d : ((q : ℤ) ^ (kq + 1)) ∣ (a * D ^ 2 * g_int sq0 tq0) :=
        dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hg0) _
      have hNc_eq : N_c = ((D * (a * sq0 + b * tq0 + d₁)) ^ 2 - D * (-D * tq0 + (a * d₂ - b * d₁)) ^ 2) -
          a * D ^ 2 * g_int sq0 tq0 := by linarith [hsq_id sq0 tq0]
      rw [hNc_eq]; exact dvd_sub hsq_d hg_d
    have h2_nd : ∀ z : ℤ, ¬ ((q : ℤ) ^ (kq + 1)) ∣ z → ¬ ((q : ℤ) ^ ((kq + 1) + 1)) ∣ (2 * z) := by
      intro z hz hd; apply hz
      by_cases hq2 : q = 2
      · subst hq2
        obtain ⟨r, hr⟩ := hd
        refine ⟨r, ?_⟩
        have h1 : (2 : ℤ) ^ (kq + 1 + 1) * r = 2 * ((2 : ℤ) ^ (kq + 1) * r) := by rw [pow_succ']; ring
        push_cast at hr ⊢; rw [h1] at hr; linarith
      · have hcop : IsCoprime ((q : ℤ) ^ (kq + 1)) 2 :=
          (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)).pow_left
        exact hcop.dvd_of_dvd_mul_left (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hd)
    have hM1_le : multiplicity q M₁ ≤ kq + 2 := by
      have : multiplicity q M₁ ≤ kq := le_max_right _ _
      omega
    intro m
    rcases hgrad with hs_nd | ht_nd
    · obtain ⟨dt, hdt_dvd, hdt_g⟩ := hensel_quad_int hq a (2 * (a * sq0 + b * tq0 + d₁)) (g_int sq0 tq0)
        (kq + 1) hg0 (h2_nd _ hs_nd) m
      refine ⟨sq0 + dt, tq0, ?_, ?_, by simp⟩
      · have hshift : g_int (sq0 + dt) tq0 = a * dt ^ 2 + 2 * (a * sq0 + b * tq0 + d₁) * dt + g_int sq0 tq0 := by
          dsimp [g_int]; ring
        rw [hshift]; exact hdt_g
      · rw [add_sub_cancel_left]; exact dvd_trans (pow_dvd_pow (q : ℤ) hM1_le) hdt_dvd
    · obtain ⟨dt, hdt_dvd, hdt_g⟩ := hensel_quad_int hq c (2 * (b * sq0 + c * tq0 + d₂)) (g_int sq0 tq0)
        (kq + 1) hg0 (h2_nd _ ht_nd) m
      refine ⟨sq0, tq0 + dt, ?_, by simp, ?_⟩
      · have hshift : g_int sq0 (tq0 + dt) = c * dt ^ 2 + 2 * (b * sq0 + c * tq0 + d₂) * dt + g_int sq0 tq0 := by
          dsimp [g_int]; ring
        rw [hshift]; exact hdt_g
      · rw [add_sub_cancel_left]; exact dvd_trans (pow_dvd_pow (q : ℤ) hM1_le) hdt_dvd
  -- Pick s_mod, t_mod ∈ ℤ by CRT over primes q ∣ M₁ (all of which lie in P!)
  let P_M1 : List ℕ := M₁.primeFactors.toList
  have hPM1_sub : ∀ q ∈ P_M1, q ∈ P := by
    intro q hq
    have hmem : q.Prime ∧ q ∣ M₁ := by
      have := Nat.mem_primeFactors.mp (Finset.mem_toList.mp hq); exact ⟨this.1, this.2.1⟩
    have hnotS : q ∉ SList := by
      intro hS
      have hcop := hM₁_cop q (List.mem_toFinset.mpr hS)
      have h1 : q ∣ Nat.gcd M₁ q := Nat.dvd_gcd hmem.2 (dvd_refl q)
      rw [hcop] at h1; exact hmem.1.not_dvd_one h1
    exact (hP_mem q).mpr ⟨hmem.1, dvd_trans hmem.2 hM1_dvd_Bbig, hnotS⟩
  have hPM1_nd : P_M1.Nodup := Finset.nodup_toList _
  have hPM1_pr : ∀ q ∈ P_M1, q.Prime := fun q hq => hP_pr q (hPM1_sub q hq)
  let s0_of : ℕ → ℤ := fun q => if hq : q ∈ P then (hlift_q q hq).choose else 0
  let t0_of : ℕ → ℤ := fun q => if hq : q ∈ P then (hlift_q q hq).choose_spec.choose else 0
  have hst0_spec : ∀ q (hq : q ∈ P), ∀ m : ℕ, ∃ s t : ℤ,
      ((q : ℤ) ^ m) ∣ g_int s t ∧
      ((q : ℤ) ^ (multiplicity q M₁)) ∣ (s - s0_of q) ∧
      ((q : ℤ) ^ (multiplicity q M₁)) ∣ (t - t0_of q) := by
    intro q hq; simp only [s0_of, t0_of, hq, ↓reduceDIte]
    exact (hlift_q q hq).choose_spec.choose_spec
  have hpw_M1 : ∀ (f : ℕ → ℤ), (P_M1.map (fun q => (f q, q ^ multiplicity q M₁))).Pairwise
      (fun x y => Nat.Coprime x.2 y.2) := by
    intro f; rw [List.pairwise_map]
    have hsub : ∀ l : List ℕ, l.Nodup → (∀ q ∈ l, q.Prime) →
        l.Pairwise (fun q1 q2 => Nat.Coprime (q1 ^ multiplicity q1 M₁) (q2 ^ multiplicity q2 M₁)) := by
      intro l hnd hpr; induction l with
      | nil => exact List.Pairwise.nil
      | cons x tl ih =>
        obtain ⟨hx_not, htl_nd⟩ := List.nodup_cons.mp hnd
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htl_nd (fun q hq => hpr q (List.mem_cons_of_mem x hq))⟩
        have hne : x ≠ y := fun h => hx_not (h ▸ hy)
        exact (((Nat.coprime_primes (hpr x List.mem_cons_self) (hpr y (List.mem_cons_of_mem x hy))).mpr hne).pow_left _).pow_right _
    exact hsub P_M1 hPM1_nd hPM1_pr
  obtain ⟨s_mod, hs_mod⟩ := crt_int_list (P_M1.map fun q => (s0_of q, q ^ multiplicity q M₁))
    (fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact pow_pos (hPM1_pr q hq).pos _)
    (hpw_M1 s0_of)
  obtain ⟨t_mod, ht_mod⟩ := crt_int_list (P_M1.map fun q => (t0_of q, q ^ multiplicity q M₁))
    (fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact pow_pos (hPM1_pr q hq).pos _)
    (hpw_M1 t0_of)
  let v_mod : ℤ := D * (a * s_mod + b * t_mod + d₁)
  let u_mod : ℤ := -D * t_mod + (a * d₂ - b * d₁)
  let v_Q : ℚ := (D : ℚ) * ((a : ℚ) * s_Q + (b : ℚ) * t_Q + (d₁ : ℚ))
  let u_Q : ℚ := -(D : ℚ) * t_Q + ((a : ℚ) * (d₂ : ℚ) - (b : ℚ) * (d₁ : ℚ))
  have hQ_vu : v_Q ^ 2 - (D : ℚ) * u_Q ^ 2 = (N_c : ℚ) := by
    have h1 : v_Q ^ 2 - (D : ℚ) * u_Q ^ 2 =
        (a : ℚ) * (D : ℚ) ^ 2 * ((a : ℚ) * s_Q ^ 2 + 2 * (b : ℚ) * s_Q * t_Q + (c : ℚ) * t_Q ^ 2 +
          2 * (d₁ : ℚ) * s_Q + 2 * (d₂ : ℚ) * t_Q + 2 * (f₀ : ℚ)) + (N_c : ℚ) := by
      dsimp [v_Q, u_Q, D, N_c]; push_cast; ring
    rw [h1, hQ, mul_zero, zero_add]
  obtain ⟨v₀, u₀, hvu₀, hden_vu₀, hcongr_vu₀⟩ :=
    weak_approx_norm_eq D N_c hD_nsq hNc v_Q u_Q hQ_vu M₁ hM₁_pos P hP_pr hP_nd v_mod u_mod (by
      intro q hqP m
      obtain ⟨sq, tq, hgq, hsq_c, htq_c⟩ := hst0_spec q hqP m
      refine ⟨D * (a * sq + b * tq + d₁), -D * tq + (a * d₂ - b * d₁), ?_, ?_⟩
      · rw [hsq_id sq tq, add_sub_cancel_right]
        exact dvd_mul_of_dvd_right hgq _
      · intro hqM1
        have hqPM1 : q ∈ P_M1 := Finset.mem_toList.mpr (Nat.mem_primeFactors.mpr ⟨hP_pr q hqP, hqM1, hM₁_pos.ne'⟩)
        have hsm : ((q : ℤ) ^ multiplicity q M₁) ∣ (s_mod - s0_of q) := by
          simpa using hs_mod (s0_of q, q ^ multiplicity q M₁) (List.mem_map.mpr ⟨q, hqPM1, rfl⟩)
        have htm : ((q : ℤ) ^ multiplicity q M₁) ∣ (t_mod - t0_of q) := by
          simpa using ht_mod (t0_of q, q ^ multiplicity q M₁) (List.mem_map.mpr ⟨q, hqPM1, rfl⟩)
        have hs_diff : ((q : ℤ) ^ multiplicity q M₁) ∣ (sq - s_mod) := by
          have : sq - s_mod = (sq - s0_of q) - (s_mod - s0_of q) := by ring
          rw [this]; exact dvd_sub hsq_c hsm
        have ht_diff : ((q : ℤ) ^ multiplicity q M₁) ∣ (tq - t_mod) := by
          have : tq - t_mod = (tq - t0_of q) - (t_mod - t0_of q) := by ring
          rw [this]; exact dvd_sub htq_c htm
        constructor
        · have heq : D * (a * sq + b * tq + d₁) - v_mod = D * (a * (sq - s_mod) + b * (tq - t_mod)) := by
            dsimp [v_mod]; ring
          rw [heq]; exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hs_diff _) (dvd_mul_of_dvd_right ht_diff _)) _
        · have heq : -D * tq + (a * d₂ - b * d₁) - u_mod = -D * (tq - t_mod) := by
            dsimp [u_mod]; ring
          rw [heq]; exact dvd_mul_of_dvd_right ht_diff _)
  -- Every prime dividing M_all_big divides B_big (since M₁ ∣ a.natAbs * D.natAbs ∣ B_big)!
  have hpr_M_to_P : ∀ q : ℕ, q.Prime → q ∉ SList → q ∣ M_all_big → q ∈ P := by
    intro q hq hqS hqM
    apply (hP_mem q).mpr; refine ⟨hq, ?_, hqS⟩
    dsimp [M_all_big] at hqM
    rcases hq.dvd_mul.mp hqM with h1 | hF'
    · rcases hq.dvd_mul.mp h1 with h2 | hM1'
      · exact dvd_trans h2 ⟨a.natAbs * (F.map Prod.fst).prod, by dsimp [B_big]; ring⟩
      · exact dvd_trans hM1' hM1_dvd_Bbig
    · exact dvd_trans hF' ⟨2 * D.natAbs * N_c.natAbs * a.natAbs, by dsimp [B_big]; ring⟩
  obtain ⟨q, v, u, hq_pr, hq_odd, hq_gt, hq_F, hvu_eq, hvL, huL, hv_diff, hu_diff⟩ :=
    exists_prime_lift_norm_eq D N_c hD_nsq hNc M₁ hM₁_pos SList hSList F hF v₀ u₀ hvu₀
      (fun p hp hpd hpS hpM => (hden_vu₀ p (hpr_M_to_P p hp hpS hpM)).1 hpd)
      (fun p hp hpd hpS hpM => (hden_vu₀ p (hpr_M_to_P p hp hpS hpM)).2 hpd)
      v_mod u_mod
      (fun p hp hpM1 => by
        have hpS : p ∉ SList := fun hS => by
          have h1 : p ∣ Nat.gcd M₁ p := Nat.dvd_gcd hpM1 (dvd_refl p)
          rw [hM₁_cop p (List.mem_toFinset.mpr hS)] at h1; exact hp.not_dvd_one h1
        exact (hcongr_vu₀ p hp hpM1 ((hP_mem p).mpr ⟨hp, dvd_trans hpM1 hM1_dvd_Bbig, hpS⟩)).1)
      (fun p hp hpM1 => by
        have hpS : p ∉ SList := fun hS => by
          have h1 : p ∣ Nat.gcd M₁ p := Nat.dvd_gcd hpM1 (dvd_refl p)
          rw [hM₁_cop p (List.mem_toFinset.mpr hS)] at h1; exact hp.not_dvd_one h1
        exact (hcongr_vu₀ p hp hpM1 ((hP_mem p).mpr ⟨hp, dvd_trans hpM1 hM1_dvd_Bbig, hpS⟩)).2)
      N_bound
  let L' := Algebra.adjoin ℤ ((fun p : ℕ => (p : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))
  have huS_inv : (u_S : ℚ)⁻¹ ∈ L' :=
    inv_nat_mem_adjoin rfl huS_pos (fun p hp hpd => Or.inr (huS_S p hp hpd))
  let t : ℚ := ((a : ℚ) * (d₂ : ℚ) - (b : ℚ) * (d₁ : ℚ) - u) / (D : ℚ)
  let s : ℚ := (v + (b : ℚ) * u - (a : ℚ) * ((b : ℚ) * (d₂ : ℚ) - (c : ℚ) * (d₁ : ℚ))) / ((a : ℚ) * (D : ℚ))
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
  have hst_eq : (a : ℚ) * s ^ 2 + 2 * (b : ℚ) * s * t + (c : ℚ) * t ^ 2 +
      2 * (d₁ : ℚ) * s + 2 * (d₂ : ℚ) * t + 2 * (f₀ : ℚ) = 0 := by
    have hv_rec : (D : ℚ) * ((a : ℚ) * s + (b : ℚ) * t + (d₁ : ℚ)) = v := by
      dsimp [s, t]; field_simp [haQ, hDQ]; dsimp [D]; push_cast; ring
    have hu_rec : -(D : ℚ) * t + ((a : ℚ) * (d₂ : ℚ) - (b : ℚ) * (d₁ : ℚ)) = u := by
      dsimp [t]; field_simp [hDQ]; ring
    have hmul : (a : ℚ) * (D : ℚ) ^ 2 * ((a : ℚ) * s ^ 2 + 2 * (b : ℚ) * s * t + (c : ℚ) * t ^ 2 +
        2 * (d₁ : ℚ) * s + 2 * (d₂ : ℚ) * t + 2 * (f₀ : ℚ)) = 0 := by
      have hid : (D : ℚ) ^ 2 * ((a : ℚ) * s + (b : ℚ) * t + (d₁ : ℚ)) ^ 2 -
          (D : ℚ) * (-(D : ℚ) * t + ((a : ℚ) * (d₂ : ℚ) - (b : ℚ) * (d₁ : ℚ))) ^ 2 =
          (a : ℚ) * (D : ℚ) ^ 2 * ((a : ℚ) * s ^ 2 + 2 * (b : ℚ) * s * t + (c : ℚ) * t ^ 2 +
            2 * (d₁ : ℚ) * s + 2 * (d₂ : ℚ) * t + 2 * (f₀ : ℚ)) + (N_c : ℚ) := by
        dsimp [D, N_c]; push_cast; ring
      have hv2 : ((D : ℚ) * ((a : ℚ) * s + (b : ℚ) * t + (d₁ : ℚ))) ^ 2 =
          (D : ℚ) ^ 2 * ((a : ℚ) * s + (b : ℚ) * t + (d₁ : ℚ)) ^ 2 := by ring
      rw [← hv2, hv_rec, hu_rec, hvu_eq] at hid
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero haQ (pow_ne_zero 2 hDQ))
  have haD_sign : (a : ℚ) * (D : ℚ) = (M₁ : ℚ) * (u_S : ℚ) ∨
      (a : ℚ) * (D : ℚ) = -((M₁ : ℚ) * (u_S : ℚ)) := by
    have h1 : (a * D).natAbs = M₁ * u_S := by rw [Int.natAbs_mul, huS_mul]
    rcases Int.natAbs_eq (a * D) with h | h
    · left; have := congrArg (Int.cast (R := ℚ)) h; rw [h1] at this; push_cast at this; exact this
    · right; have := congrArg (Int.cast (R := ℚ)) h; rw [h1] at this; push_cast at this; exact this
  have hM1Q : (M₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁_pos.ne'
  have huSQ : (u_S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr huS_pos.ne'
  have htL : t ∈ L' := by
    have ht_eq : t = (t_mod : ℚ) - (a : ℚ) * (u - (u_mod : ℚ)) / ((a : ℚ) * (D : ℚ)) := by
      dsimp [t, u_mod]; push_cast; field_simp [haQ, hDQ]; ring
    rw [ht_eq]
    rcases haD_sign with h | h
    · have h2 : (t_mod : ℚ) - (a : ℚ) * (u - (u_mod : ℚ)) / ((a : ℚ) * (D : ℚ)) =
          (t_mod : ℚ) - (a : ℚ) * ((u - (u_mod : ℚ)) / (M₁ : ℚ)) * (u_S : ℚ)⁻¹ := by
        rw [h]; field_simp [hM1Q, huSQ]
      rw [h2]
      exact L'.sub_mem (L'.intCast_mem t_mod) (L'.mul_mem (L'.mul_mem (L'.intCast_mem a) hu_diff) huS_inv)
    · have h2 : (t_mod : ℚ) - (a : ℚ) * (u - (u_mod : ℚ)) / ((a : ℚ) * (D : ℚ)) =
          (t_mod : ℚ) + (a : ℚ) * ((u - (u_mod : ℚ)) / (M₁ : ℚ)) * (u_S : ℚ)⁻¹ := by
        rw [h]; field_simp [hM1Q, huSQ]; ring
      rw [h2]
      exact ((⟨_, L'.intCast_mem t_mod⟩ : L') + ⟨_, L'.mul_mem (L'.mul_mem (L'.intCast_mem a) hu_diff) huS_inv⟩).2
  have hsL : s ∈ L' := by
    have hs_eq : s = (s_mod : ℚ) + ((v - (v_mod : ℚ)) + (b : ℚ) * (u - (u_mod : ℚ))) / ((a : ℚ) * (D : ℚ)) := by
      dsimp [s, v_mod, u_mod]; push_cast; field_simp [haQ, hDQ]; dsimp [D]; push_cast; ring
    rw [hs_eq]
    rcases haD_sign with h | h
    · have h2 : (s_mod : ℚ) + ((v - (v_mod : ℚ)) + (b : ℚ) * (u - (u_mod : ℚ))) / ((a : ℚ) * (D : ℚ)) =
          (s_mod : ℚ) + (((v - (v_mod : ℚ)) / (M₁ : ℚ)) + (b : ℚ) * ((u - (u_mod : ℚ)) / (M₁ : ℚ))) * (u_S : ℚ)⁻¹ := by
        rw [h]; field_simp [hM1Q, huSQ]
      rw [h2]
      exact ((⟨_, L'.intCast_mem s_mod⟩ : L') +
        ⟨_, L'.mul_mem ((⟨_, hv_diff⟩ : L') + ⟨_, L'.mul_mem (L'.intCast_mem b) hu_diff⟩).2 huS_inv⟩).2
    · have h2 : (s_mod : ℚ) + ((v - (v_mod : ℚ)) + (b : ℚ) * (u - (u_mod : ℚ))) / ((a : ℚ) * (D : ℚ)) =
          (s_mod : ℚ) - (((v - (v_mod : ℚ)) / (M₁ : ℚ)) + (b : ℚ) * ((u - (u_mod : ℚ)) / (M₁ : ℚ))) * (u_S : ℚ)⁻¹ := by
        rw [h]; field_simp [hM1Q, huSQ]; ring
      rw [h2]
      exact L'.sub_mem (L'.intCast_mem s_mod)
        (L'.mul_mem ((⟨_, hv_diff⟩ : L') + ⟨_, L'.mul_mem (L'.intCast_mem b) hu_diff⟩).2 huS_inv)
  exact ⟨q, s, t, hq_pr, hq_odd, hq_gt, hq_F, hst_eq, hsL, htL⟩

end Conic2Lift

end PrimeQuadraticDecision
