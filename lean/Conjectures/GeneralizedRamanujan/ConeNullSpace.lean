import Mathlib

theorem Conjectures.GeneralizedRamanujan.ConeNullSpace : (by
  classical
  exact ∀ (d : ℕ) (T : Fin d → Module.End ℂ ((Fin d → ℕ) → ℂ)), (∀ i f x, T i f x=f (x+Pi.single i 1)) → ∀ i : Fin d, ∃ U : Submodule ℂ ((Fin d → ℕ) → ℂ), (∀ f, (f ∈ U ↔ ∀ x : (Fin d → ℕ), Filter.Tendsto (fun n : ℕ => f (x+Pi.single i n)) Filter.atTop (nhds 0))) ∧ ∀ j, ∀ f ∈ U, T j f ∈ U) := by
  intro d T h i
  let U : Submodule ℂ ((Fin d → ℕ) → ℂ) :=
    { carrier := {f | ∀ x : Fin d → ℕ,
        Filter.Tendsto (fun n : ℕ => f (x + Pi.single i n)) Filter.atTop (nhds 0)}, add_mem' := by
        intro f g hf hg x
        have hsum : Filter.Tendsto
            (fun n : ℕ => f (x + Pi.single i n) + g (x + Pi.single i n))
            Filter.atTop (nhds (0 + 0)) := (hf x).add (hg x)
        simpa [Pi.add_apply] using hsum
      zero_mem' := by
        intro x
        simpa using (tendsto_const_nhds (x := (0 : ℂ)))
      smul_mem' := by
        intro c f hf x
        have hsmul : Filter.Tendsto
            (fun n : ℕ => c * f (x + Pi.single i n))
            Filter.atTop (nhds (c * 0)) := (hf x).const_mul c
        simpa [Pi.smul_apply] using hsmul }
  refine ⟨U, ?_, ?_⟩
  · intro f
    rfl
  · intro j f hf x
    have hfun : (fun n : ℕ => (T j f) (x + Pi.single i n)) =
        (fun n : ℕ => f ((x + Pi.single j 1) + Pi.single i n)) := by
      funext n
      calc
        (T j) f (x + Pi.single i n) = f ((x + Pi.single i n) + Pi.single j 1) := h j f _
        _ = f ((x + Pi.single j 1) + Pi.single i n) := by rw [add_right_comm]
    change ∀ y : Fin d → ℕ, Filter.Tendsto (fun n : ℕ => f (y + Pi.single i n)) Filter.atTop (nhds 0) at hf
    have hx := hf (x + Pi.single j 1)
    change Filter.Tendsto (fun n : ℕ => (T j f) (x + Pi.single i n))
      Filter.atTop (nhds 0)
    rw [hfun]
    exact hx
