import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.WordsRed
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMono
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflLead2
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LiftFinal

/-!
Density words (last part of the proof of Thm 2.1), field `Good.long_words`.

* `exists_kernel` : for every `m` there is a nonempty reduced word whose matrix is the identity
  modulo `m^m` (from `mono_word` at degree `m + 2`, then free reduction; nonempty because the
  degree `m + 2` term is nonzero).
* `phi_low` : an evaluation `phi` with `F | phi A, phi B, phi C` maps `m^n` into `(F^n)`.
* `long_words_of` : from one exact reduced word `sigma`, the words `g h g^-1 sigma`
  (`g` alternating in the letters `0, 2`, `h` in the congruence subgroup with both ends `1`)
  are reduced, arbitrarily long, and exact (exactness only depends on `nu` modulo `F^m`).
-/

namespace SurfaceCore

open MvPolynomial Matrix

noncomputable section

theorem exists_kernel (m : ℕ) : ∃ u : List (Fin 3), List.IsChain (· ≠ ·) u ∧ u ≠ [] ∧
    mlow m (wmat u - 1) := by
  set n := m + 2 with hndef
  set e : Fin 3 → ℕ := ![n - 1, 1, 0] with hedef
  have he0 : e 0 = n - 1 := rfl
  have he1 : e 1 = 1 := rfl
  have he2 : e 2 = 0 := rfl
  have hn : edeg e = n := by simp only [edeg, he0, he1, he2]; omega
  have hm : Mixed e := Or.inl ⟨by rw [he0]; omega, by rw [he1]; omega⟩
  set i : Fin 3 := if (n - 1) % 2 = 0 then 1 else 2 with hidef
  have hl : labIs e i := by
    simp only [labIs, he0, he1, he2, hidef]
    split_ifs with h <;> simp_all <;> omega
  obtain ⟨w, ε, hε, hL, -⟩ := mono_word n e hn hm i hl
  refine ⟨red w, red_chain w, ?_, ?_⟩
  · intro hnil
    have h1 : wmat w = 1 := by rw [← wmat_red, hnil, wmat_nil]
    rw [h1] at hL
    have hL2 := lead2_hc_k (by omega) (lead2_of_lead hL)
    obtain ⟨a, b, hab, hJ⟩ : ∃ a b : Fin 3, a ≠ b ∧ Jm i a b = 1 := by
      by_cases h : (n - 1) % 2 = 0
      · have : i = 1 := by rw [hidef, if_pos h]
        rw [this]; exact ⟨2, 0, by decide, by simp [Jm]⟩
      · have : i = 2 := by rw [hidef, if_neg h]
        rw [this]; exact ⟨0, 1, by decide, by simp [Jm]⟩
    have hab' := hL2 a b
    rw [Matrix.one_apply_ne hab, map_zero, Matrix.smul_apply, hJ, smul_eq_mul, mul_one] at hab'
    have hc : ((ε : P3) * 2 ^ n) = C (ε * 2 ^ n) := by simp
    have hmono : (mono e).IsHomogeneous n := by
      have := ((isHomogeneous_X_pow (R := ℤ) (0 : Fin 3) (e 0)).mul
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 3) (e 1))).mul
        (isHomogeneous_X_pow (R := ℤ) (2 : Fin 3) (e 2))
      have hd : e 0 + e 1 + e 2 = n := hn
      rw [hd] at this
      exact this
    have hhom : ((ε : P3) * 2 ^ n * mono e).IsHomogeneous n := by
      rw [hc]; exact hmono.C_mul _
    rw [homogeneousComponent_eq_self hhom, hc] at hab'
    have hne : C (ε * 2 ^ n) * mono e ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · rw [Ne, C_eq_zero]
        refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
        rcases hε with rfl | rfl <;> norm_num
      · simp only [mono]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)))
          (pow_ne_zero _ (X_ne_zero _))
    exact hne hab'.symm
  · rw [wmat_red]; exact mlow_mono (by omega) hL.sub_one

/-- Evaluations sending the letters into `(F)` send `m^n` into `(F^n)`. -/
theorem phi_low (F : Polynomial ℤ) (φ : P3 →+* Polynomial ℤ) (y : Fin 3 → Polynomial ℤ)
    (hφ : ∀ i, φ (X i) = F * y i) {n : ℕ} {p : P3} (hp : low n p) : F ^ n ∣ φ p := by
  rw [p.as_sum, map_sum]
  refine Finset.dvd_sum (fun s hs => ?_)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine dvd_mul_of_dvd_right ?_ _
  have h1 : F ^ s.degree ∣ ∏ i ∈ s.support, φ (X i ^ s i) := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => by
      rw [map_pow, hφ, mul_pow]; exact dvd_mul_right _ _)
  exact (pow_dvd_pow F (hp s hs)).trans h1

theorem phi_kernel (F : Polynomial ℤ) (φ : P3 →+* Polynomial ℤ) (y : Fin 3 → Polynomial ℤ)
    (hφ : ∀ i, φ (X i) = F * y i) {m : ℕ} {v : List (Fin 3)} (hv : mlow m (wmat v - 1))
    (x : Fin 3 → Polynomial ℤ) (j : Fin 3) :
    F ^ m ∣ (φ.mapMatrix (wmat v) *ᵥ x) j - x j := by
  have e : (φ.mapMatrix (wmat v) *ᵥ x) j - x j = (φ.mapMatrix (wmat v - 1) *ᵥ x) j := by
    rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  rw [e]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_left ?_ _)
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact phi_low F φ y hφ (hv j k)

namespace LiftHyp

variable {D : Data}

/-- Field `Good.long_words`, from one exact reduced word for each `W e`. -/
theorem long_words_of (L : LiftHyp D) (W : ℕ → Prop)
    (start : ∀ e : ℕ, W e → ∃ σ : List (Fin 3), Reduced σ ∧ D.Exact e σ) :
    ∀ e : ℕ, W e → ∀ N : ℕ, ∃ w : List (Fin 3), Reduced w ∧ N ≤ w.length ∧
      ∃ x y z : Polynomial ℤ, D.fwdQ e (Data.toQ x) (Data.toQ y) (Data.toQ z) =
        fun i => Data.toQ (D.orb w i) := by
  intro e he N
  obtain ⟨σ, hσr, hσe⟩ := start e he
  obtain ⟨u, hu, hne, hum⟩ := exists_kernel L.m
  obtain ⟨h, hh, hh1, hh2, hhm⟩ := ends_one u hu hne hum
  obtain ⟨i, j, hij, hi1, hj1, hiσ⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ 1 ∧ j ≠ 1 ∧
      ∀ x ∈ σ.head?, x ≠ i := by
    by_cases hσ0 : σ.head? = some 0
    · refine ⟨2, 0, by decide, by decide, by decide, fun x hx => ?_⟩
      rw [hσ0] at hx; simp at hx; subst hx; decide
    · refine ⟨0, 2, by decide, by decide, by decide, fun x hx hxi => ?_⟩
      subst hxi; exact hσ0 hx
  set g := alt i j (N + 1) with hg
  have hgc := alt_chain hij (N + 1)
  have hgne : g ≠ [] := by simp [hg, alt]
  have hhne : h ≠ [] := by intro h0; rw [h0] at hh1; simp at hh1
  set v := g ++ h ++ g.reverse with hv
  have hvm : mlow L.m (wmat v - 1) := by
    rw [hv, wmat_append, wmat_append]
    exact mlow_conj (wmat_mul_reverse g) hhm
  refine ⟨v ++ σ, ?_, ?_, ?_⟩
  · rw [reduced_iff_chain]
    have c1 : List.IsChain (· ≠ ·) (g ++ h) := by
      refine List.IsChain.append hgc hh (fun x hx y hy => ?_)
      rw [alt_last i j (N + 1) x hx]
      rw [hh1] at hy; simp at hy; subst hy; exact hj1
    have hlast : (g ++ h).getLast? = some 1 := by
      rw [List.getLast?_append, hh2]; rfl
    have c2 : List.IsChain (· ≠ ·) v := by
      refine List.IsChain.append c1 ?_ (fun x hx y hy => ?_)
      · exact List.isChain_reverse.mpr (hgc.imp (fun a b hab => Ne.symm hab))
      · rw [hlast] at hx; simp at hx; subst hx
        rw [List.head?_reverse] at hy
        rw [alt_last i j (N + 1) y hy]; exact Ne.symm hj1
    have hvlast : ∀ x ∈ v.getLast?, x = i := by
      intro x hx
      rw [hv, List.getLast?_append, List.getLast?_reverse] at hx
      have hgh : ∃ z, g.head? = some z := by
        cases hgg : g with
        | nil => exact absurd hgg hgne
        | cons a _ => exact ⟨a, rfl⟩
      obtain ⟨z, hz⟩ := hgh
      rw [hz] at hx
      simp at hx; subst hx
      exact alt_head i j (N + 1) _ hz
    refine List.IsChain.append c2 ((reduced_iff_chain σ).mp hσr) (fun x hx y hy => ?_)
    rw [hvlast x hx]
    exact Ne.symm (hiσ y hy)
  · simp [hv, hg, alt_length]; omega
  · have hex := L.exact_congr e (v ++ σ) σ (fun k => ?_) hσe
    · exact hex
    have a1 := L.loc (v ++ σ) k
    have a2 := L.loc σ k
    have a3 := phi_kernel L.F L.φ L.y L.φX hvm (L.φ.mapMatrix (wmat σ) *ᵥ L.v0) k
    rw [wmat_append, map_mul, ← Matrix.mulVec_mulVec] at a1
    have e1 : L.ν (v ++ σ) k - L.ν σ k =
        (L.ν (v ++ σ) k - (L.φ.mapMatrix (wmat v) *ᵥ (L.φ.mapMatrix (wmat σ) *ᵥ L.v0)) k)
        - (L.ν σ k - (L.φ.mapMatrix (wmat σ) *ᵥ L.v0) k)
        + ((L.φ.mapMatrix (wmat v) *ᵥ (L.φ.mapMatrix (wmat σ) *ᵥ L.v0)) k
          - (L.φ.mapMatrix (wmat σ) *ᵥ L.v0) k) := by ring
    rw [e1]
    exact dvd_add (dvd_sub a1 a2) a3

end LiftHyp

/-- The starting words of `long_words_of`, from the fields `encode` and `orbit`. -/
theorem start_of (D : Data) (W : ℕ → Prop)
    (henc : ∀ e : ℕ, W e ↔ ∃ x y z : Polynomial ℤ, Enc D.P ℤ e x y z)
    (horb : ∀ (e : ℕ) (x y z : Polynomial ℤ), Enc D.P ℤ e x y z →
      ∃ w : List (Fin 3), Reduced w ∧
        D.fwdQ e (Data.toQ x) (Data.toQ y) (Data.toQ z) = fun i => Data.toQ (D.orb w i)) :
    ∀ e : ℕ, W e → ∃ σ : List (Fin 3), Reduced σ ∧ D.Exact e σ := by
  intro e he
  obtain ⟨x, y, z, h⟩ := (henc e).mp he
  obtain ⟨w, hw, hx⟩ := horb e x y z h
  exact ⟨w, hw, x, y, z, hx⟩

end

end SurfaceCore
