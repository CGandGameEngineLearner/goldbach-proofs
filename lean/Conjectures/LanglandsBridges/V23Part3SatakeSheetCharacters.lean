import Mathlib

theorem Conjectures.LanglandsBridges.V23Part3SatakeSheetCharacters : (by
  classical
  exact
    ∀ (T : Type) [CommGroup T] (n : ℕ) (θ : MulAut T)
      (F : MulAut (Fin (n+1) → T)),
      (∀ x, F x 0 = θ (x (Fin.last n))) →
      (∀ x (i : Fin n), F x i.succ = x i.castSucc) →
      (∀ χ : (Fin (n+1) → T) →* ℂˣ, (∀ x, χ (F x) = χ x) →
        ∃! μ : T →* ℂˣ, (∀ t, μ (θ t) = μ t) ∧
          (∀ x, χ x = ∏ i, μ (x i)) ∧
          (∀ x, χ x = μ (∏ j ∈ Finset.range (n+1), ((F ^ j) x) 0))) ∧
      (∀ μ : T →* ℂˣ, (∀ t, μ (θ t) = μ t) →
        ∃ χ : (Fin (n+1) → T) →* ℂˣ, (∀ x, χ (F x) = χ x) ∧
          ∀ x, χ x = ∏ i, μ (x i))) := by
  classical
  intro T _ n θ F h0 hs
  have hF : ∀ (μ : T →* ℂˣ), (∀ t, μ (θ t) = μ t) → ∀ x i, μ (F x i) = μ (x (i - 1)) := by
    intro μ hμ x i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h0, hμ]
      have : (0 : Fin (n+1)) - 1 = Fin.last n := by
        rw [sub_eq_iff_eq_add]; exact (Fin.last_add_one n).symm
      rw [this]
    · rw [hs]
      have : j.succ - 1 = j.castSucc := by
        rw [sub_eq_iff_eq_add]; exact (Fin.coeSucc_eq_succ).symm
      rw [this]
  have hj1 : ∀ (j : ℕ) (h : j < n+1), j • (1 : Fin (n+1)) = ⟨j, h⟩ := by
    intro j
    induction j with
    | zero => intro h; rw [zero_nsmul]; rfl
    | succ j ih =>
      intro h
      rw [succ_nsmul, ih (by omega)]
      exact Fin.coeSucc_eq_succ (a := (⟨j, by omega⟩ : Fin n))
  have hFj : ∀ (μ : T →* ℂˣ), (∀ t, μ (θ t) = μ t) → ∀ (j : ℕ) x i, μ ((F ^ j) x i) = μ (x (i - j • (1 : Fin (n+1)))) := by
    intro μ hμ j
    induction j with
    | zero => intro x i; rw [pow_zero, MulAut.one_apply, zero_nsmul, sub_zero]
    | succ j ih =>
      intro x i
      rw [pow_succ, MulAut.mul_apply, ih, hF μ hμ, succ_nsmul, sub_sub]
  constructor
  · intro χ hχ
    let ν : Fin (n+1) → T →* ℂˣ := fun i => χ.comp (MonoidHom.mulSingle (fun _ => T) i)
    have hν : ∀ i t, ν i t = χ (Pi.mulSingle i t) := fun _ _ => rfl
    have hsucc : ∀ (i : Fin n) t, ν i.succ t = ν i.castSucc t := by
      intro i t
      rw [hν, hν, ← hχ (Pi.mulSingle i.castSucc t)]
      congr 1
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · rw [h0, Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero i).symm, Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last i).ne', map_one]
      · rw [hs]
        by_cases hl : l = i
        · subst hl; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
        · rw [Pi.mulSingle_eq_of_ne (fun h => hl (Fin.succ_injective _ h)),
            Pi.mulSingle_eq_of_ne (fun h => hl (Fin.castSucc_injective _ h))]
    have hall : ∀ i t, ν i t = ν 0 t := by
      intro i t
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [hsucc, ih]
    have hlast : ∀ t, ν 0 (θ t) = ν (Fin.last n) t := by
      intro t
      rw [hν, hν, ← hχ (Pi.mulSingle (Fin.last n) t)]
      congr 1
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · rw [h0, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [hs, Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero l), Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last l).ne]
    have hθ : ∀ t, ν 0 (θ t) = ν 0 t := fun t => by rw [hlast, hall]
    have hprod : ∀ x, χ x = ∏ i, ν 0 (x i) := by
      intro x
      conv_lhs => rw [← Finset.univ_prod_mulSingle x]
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hall i (x i)
    refine ⟨ν 0, ⟨hθ, hprod, fun x => ?_⟩, ?_⟩
    · rw [hprod, map_prod, Finset.prod_range]
      simp only [hFj (ν 0) hθ, hj1 _ (Fin.isLt _), Fin.eta, zero_sub]
      exact (Equiv.prod_comp (Equiv.neg (Fin (n+1))) fun i => ν 0 (x i)).symm
    · rintro μ ⟨-, h, -⟩
      ext t
      rw [hν, h, Finset.prod_eq_single 0, Pi.mulSingle_eq_same]
      · intro i _ hi; rw [Pi.mulSingle_eq_of_ne hi, map_one]
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro μ hμ
    have e : ∀ x, (∏ i, μ.comp (Pi.evalMonoidHom (fun _ : Fin (n+1) => T) i)) x = ∏ i, μ (x i) := fun x => by
      rw [MonoidHom.finsetProd_apply]; rfl
    refine ⟨∏ i, μ.comp (Pi.evalMonoidHom (fun _ : Fin (n+1) => T) i), fun x => ?_, e⟩
    rw [e, e]
    simp only [hF μ hμ]
    exact Equiv.prod_comp (Equiv.subRight (1 : Fin (n+1))) fun i => μ (x i)
