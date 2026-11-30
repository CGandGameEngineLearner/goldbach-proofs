import New.Derivatives.Field.HalfIdeal

/-!
# The bottom stage inside every stage of the cyclotomic tower

The stage fields `P.E s = F(ζ_{q₁ s})` of the cyclotomic tower over the host `F = P.F` are defined
separately for each `s`. Since `q₁ 0` divides `q₁ s`, the bottom stage `P.E 0` embeds in `P.E s`
over `F`. For any such embedding the CM type of `P.E s` restricts to that of `P.E 0` (both are
"the embedding at which `r_F` has positive imaginary part"), and the element `ȷ` of the Weil data
of `P.E s` is the image of that of `P.E 0` (both are the image of `P.j₀` in `F`).

## Main definitions and statements

* `New.Parameters.stageZeroHom P s : P.E 0 →ₐ[P.F] P.E s`.
* `New.Parameters.phi_stageZeroHom`: the CM type restricts.
* `New.Parameters.weilData_j_stageZeroHom`: `ȷ` is the image of `ȷ`.
* `New.Parameters.smul_mem_idealLattice_unit`: the dictionary lattice is stable under the integers.
-/

noncomputable section

namespace New.Parameters

open NumberField Polynomial Space

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  (s : ℕ)

/-- The order of the root of unity of the bottom stage divides that of every stage. -/
lemma q₁_zero_dvd_q₁ : P.q₁ 0 ∣ P.q₁ s := by
  refine Nat.mul_dvd_mul_left _ ?_
  rw [towerDeg, towerDeg]
  simp only [Nat.log_zero_right, zero_add, pow_zero, mul_one]
  exact Dvd.dvd.mul_right (pow_dvd_pow 3 (Nat.le_add_left 5 _)) _

/-- The polynomial `X ^ (q₁ 0) - 1` splits in every stage. -/
lemma splits_X_pow_q₁_zero_sub_one :
    Splits ((X ^ P.q₁ 0 - 1 : P.F[X]).map (algebraMap P.F (P.E s))) := by
  have h_ne : P.q₁ s / P.q₁ 0 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) (P.q₁_zero_dvd_q₁ s)) (NeZero.pos _)).ne'
  have h := (isPrimitiveRoot_zeta (P := P) (s := s)).pow_of_dvd h_ne
    (Nat.div_dvd_of_dvd (P.q₁_zero_dvd_q₁ s))
  rw [Nat.div_div_self (P.q₁_zero_dvd_q₁ s) (NeZero.ne _)] at h
  simpa using X_pow_sub_one_splits h

/-- An embedding over the host `F` of the bottom stage `P.E 0` in the stage `P.E s`. -/
def stageZeroHom : P.E 0 →ₐ[P.F] P.E s :=
  haveI : IsSplittingField P.F (P.E 0) (X ^ P.q₁ 0 - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one (P.q₁ 0) P.F (P.E 0)
  IsSplittingField.lift (P.E 0) (X ^ P.q₁ 0 - 1 : P.F[X]) (P.splits_X_pow_q₁_zero_sub_one s)

/-- The CM type of `P.E s` restricts to the CM type of the bottom stage. -/
theorem phi_stageZeroHom (w : InfinitePlace (P.E s)) (x : P.E 0) :
    Φ w (P.stageZeroHom s x) = Φ (w.comap (P.stageZeroHom s).toRingHom) x := by
  have h := P.embOfPlace_eq_of_mk_eq 0 (v := w.comap (P.stageZeroHom s).toRingHom)
    (φ := (Φ w).comp (P.stageZeroHom s).toRingHom) (by
      conv_rhs => rw [← mk_Φ w]
      rfl) (by
      have h_r : (P.stageZeroHom s) (P.rE 0) = P.rE s := (P.stageZeroHom s).commutes P.rF
      change 0 < (Φ w ((P.stageZeroHom s) (P.rE 0))).im
      rw [h_r]
      exact P.phi_rE_im_pos s w)
  exact congr($h x)

/-- The element `ȷ` of the Weil data of `P.E s` is the image of that of the bottom stage. -/
theorem weilData_j_stageZeroHom :
    (WeilData.j : P.E s) = P.stageZeroHom s (WeilData.j : P.E 0) :=
  ((P.stageZeroHom s).commutes P.j₀).symm

/-- The dictionary lattice of `P.E s` is stable under the integers of `P.E s`. -/
theorem smul_mem_idealLattice_unit (c : 𝓞 (P.E s)) (γ : Unit → P.E s)
    (hγ : γ ∈ idealLattice (P.E s) Unit) : (c : P.E s) • γ ∈ idealLattice (P.E s) Unit := by
  rw [mem_idealLattice_iff_forall_mem_halfIdeal] at hγ ⊢
  intro i
  have h := Submodule.smul_mem _ c (FractionalIdeal.mem_coeToSubmodule.2 (hγ i))
  rw [FractionalIdeal.mem_coeToSubmodule, Algebra.smul_def] at h
  exact h

end New.Parameters
