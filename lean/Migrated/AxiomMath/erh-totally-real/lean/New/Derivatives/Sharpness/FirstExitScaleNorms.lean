import New.Derivatives.Sharpness.H1CubicalCharacterBridge

/-!
# The Cartier scales on the occupied rows of a first exit (field `htlam`)

The first-exit record `UnramifiedTateFirstExitData` has the field

    htlam : ∀ x, ‖actualVarpi D p hcop hp_d (emb x)‖ = ‖lam t (p : ℂ_[p]) x‖,

where `emb` embeds the coordinates of the occupied rows into the places of the CM field and
`t r` has the norm `p ^ (-radius r)` of the row `r` (field `ht`).

This file proves it for the actual embedding: the coordinate of the occupied row `r` is sent to
the place whose embedding is the `r`-th Frobenius iterate of the embedding of `τ`.

## Main results

* `ERH.GeometricSuppliers.cmFieldWord_mark_iterate_iff`: the `n`-th Frobenius iterate of the
  embedding of `τ` is in the CM type exactly when `n` is not an exit of `τ`.
* `ERH.GeometricSuppliers.frobExitSet_iterate_iff`: the exits of the place at the row `r` are
  the exits of `τ` shifted by `r`.
* `ERH.GeometricSuppliers.cmFieldWord_radius_eq_carryWeight_rowCost_iterate`: the Cartier radius
  of the place at the row `r` is the carry-weight radius of the row `r`.
* `ERH.GeometricSuppliers.norm_actualVarpi_eq_carryWeight_iterate`: the norm of `actualVarpi` at
  that place.
* `ERH.GeometricSuppliers.norm_actualVarpi_eq_norm_lam`: the field `htlam`.
-/

open MvPowerSeries NumberField New Tate.CarryWeightMinimum Tate.ScaledMulPi
  Tate.LeadingCoefficient

namespace ERH.GeometricSuppliers

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

section Radius

variable {s p h : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- The `n`-th Frobenius iterate of the embedding of a place `τ` is in the CM type if and only if
`n` is not an exit of `τ`. -/
theorem cmFieldWord_mark_iterate_iff (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d) (τ : P.Φ s) (n : ℕ) :
    (ERH.cmFieldWord (P.E s) p).mark ((ERH.cmFieldWord (P.E s) p).g^[n] (Φ τ)) ↔
      n ∉ P.frobExitSet s p τ := by
  rw [← ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ]
  change (ERH.cmFieldWord (P.E s) p).mark ((ERH.cmFieldWord (P.E s) p).g^[n] (Φ τ)) ↔
    ¬(0 < n ∧ ¬(ERH.cmFieldWord (P.E s) p).mark ((ERH.cmFieldWord (P.E s) p).g^[n] (Φ τ)))
  constructor
  · intro hm ⟨_, hnm⟩
    exact hnm hm
  · intro h'
    by_contra hnm
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact hnm ((ERH.cmFieldWord_markEquiv (P.E s) p).symm τ).2
    · exact h' ⟨hpos, hnm⟩

/-- If `h` is a period of the embedding of `τ` under Frobenius, the iterates depend only on the
exponent modulo `h`. -/
theorem cmFieldWord_iterate_mod {τ : P.Φ s}
    (hper : (ERH.cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ) (n : ℕ) :
    (ERH.cmFieldWord (P.E s) p).g^[n % h] (Φ τ) = (ERH.cmFieldWord (P.E s) p).g^[n] (Φ τ) := by
  have hdiv : n = h * (n / h) + n % h := (Nat.div_add_mod n h).symm
  have hmul_iter : ∀ q : ℕ, (ERH.cmFieldWord (P.E s) p).g^[h * q] (Φ τ) = Φ τ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
  conv_rhs => rw [hdiv, add_comm, Function.iterate_add_apply, hmul_iter]

/-- If the embedding of the place `l` is the `r`-th Frobenius iterate of the embedding of `τ`,
then `n` is an exit of `l` if and only if `n + r` is an exit of `τ`. -/
theorem frobExitSet_iterate_iff (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d) (τ l : P.Φ s) (r : ℕ)
    (hl : Φ l = (ERH.cmFieldWord (P.E s) p).g^[r] (Φ τ)) (n : ℕ) :
    n ∉ P.frobExitSet s p l ↔ n + r ∉ P.frobExitSet s p τ := by
  rw [← cmFieldWord_mark_iterate_iff hp_q1 hp_discr hp_d l n,
    ← cmFieldWord_mark_iterate_iff hp_q1 hp_discr hp_d τ (n + r), hl,
    ← Function.iterate_add_apply]

/-- **The Cartier radius on the occupied rows.** Let `h` be a period of the embedding of `τ`
under Frobenius, let the embedding of the place `l` be the `r`-th Frobenius iterate of the
embedding of `τ`, and let `dbar n` be `1` for `n < h` not an exit of `τ` and `0` for `n < h` an
exit of `τ`. Then the Cartier radius of `l` is the carry-weight radius of the row `r` of
`dbar`. -/
theorem cmFieldWord_radius_eq_carryWeight_rowCost_iterate (hh : 0 < h) (hp_q1 : ¬p ∣ P.q₁ s)
    (hp_discr : ¬((p : ℕ) : ℤ) ∣ NumberField.discr kBase) (hp_d : p ≠ P.d) (τ l : P.Φ s)
    (hper : (ERH.cmFieldWord (P.E s) p).g^[h] (Φ τ) = Φ τ) (r : ℕ)
    (hl : Φ l = (ERH.cmFieldWord (P.E s) p).g^[r] (Φ τ)) {dbar : ℕ → ℕ}
    (hd1 : ∀ n < h, n ∉ P.frobExitSet s p τ → dbar n = 1)
    (hd0 : ∀ n < h, n ∈ P.frobExitSet s p τ → dbar n = 0) :
    (ERH.cmFieldWord (P.E s) p).radius p ((ERH.cmFieldWord_markEquiv (P.E s) p).symm l) =
      (New.CarryWeight.radius p h (rowCost dbar 1) r : ℝ) := by
  classical
  have hper_l : (ERH.cmFieldWord (P.E s) p).g^[h] (Φ l) = Φ l := by
    rw [hl, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have H := cmFieldWord_radius_eq_carryWeight_rowCost hh hp_q1 hp_discr hp_d l hper_l
  dsimp only at H
  rw [H.1]
  congr 1
  unfold New.CarryWeight.radius
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hlt2 : (r + a + 1) % h < h := Nat.mod_lt _ hh
  have e1 : (ERH.cmFieldWord (P.E s) p).g^[(0 + a + 1) % h + r] (Φ τ) =
      (ERH.cmFieldWord (P.E s) p).g^[(r + a + 1) % h] (Φ τ) := by
    rw [cmFieldWord_iterate_mod hper (r + a + 1), add_comm ((0 + a + 1) % h) r,
      Function.iterate_add_apply _ r ((0 + a + 1) % h) (Φ τ),
      cmFieldWord_iterate_mod hper (0 + a + 1),
      ← Function.iterate_add_apply _ r (0 + a + 1) (Φ τ)]
    congr 1
    omega
  have key : (0 + a + 1) % h ∉ P.frobExitSet s p l ↔ (r + a + 1) % h ∉ P.frobExitSet s p τ := by
    rw [frobExitSet_iterate_iff hp_q1 hp_discr hp_d τ l r hl,
      ← cmFieldWord_mark_iterate_iff hp_q1 hp_discr hp_d τ ((0 + a + 1) % h + r),
      ← cmFieldWord_mark_iterate_iff hp_q1 hp_discr hp_d τ ((r + a + 1) % h), e1]
  simp only [rowCost, Nat.cast_one, div_one]
  by_cases hx : (r + a + 1) % h ∉ P.frobExitSet s p τ
  · rw [ite_eq_left (key.2 hx), hd1 _ hlt2 hx]
  · rw [ite_eq_right fun h' ↦ hx (key.1 h'), hd0 _ hlt2 (not_not.1 hx)]

end Radius

section Scales

variable {D : New.Data P} {p h : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]

/-- **The norm of the Cartier scale on the occupied rows.** With the hypotheses of
`cmFieldWord_radius_eq_carryWeight_rowCost_iterate`, the scale `actualVarpi` at the place `l`
has norm `p ^ (-radius r)`. -/
theorem norm_actualVarpi_eq_carryWeight_iterate (hh : 0 < h)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (τ l : D.Φ)
    (hper : (ERH.cmFieldWord D.E p).g^[h] (Φ τ) = Φ τ) (r : ℕ)
    (hl : Φ l = (ERH.cmFieldWord D.E p).g^[r] (Φ τ)) {dbar : ℕ → ℕ}
    (hd1 : ∀ n < h, n ∉ P.frobExitSet D.towerExp p τ → dbar n = 1)
    (hd0 : ∀ n < h, n ∈ P.frobExitSet D.towerExp p τ → dbar n = 0) :
    ‖actualVarpi D p hcop hp_d l‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) r : ℚ) : ℝ)) := by
  rw [norm_actualVarpi,
    cmFieldWord_radius_eq_carryWeight_rowCost_iterate hh (hp.out.coprime_iff_not_dvd.1 hcop)
      (ERH.not_dvd_discr_of_not_dvd_q₁ P (hp.out.coprime_iff_not_dvd.1 hcop)) hp_d τ l hper r hl
      hd1 hd0]

/-- **The field `htlam` of the first-exit record.** Let `h` be a period of the embedding of `τ`
under Frobenius, `dbar` the marking of the rows `n < h` that are not exits of `τ`, `t r` scalars
of norm `p ^ (-radius r)` on the occupied rows, and `emb` an embedding of the coordinates such
that the embedding of the place `emb x` is the Frobenius iterate, of exponent the row of `x`, of
the embedding of `τ`. Then `actualVarpi` at `emb x` has the norm of `lam t p x`. -/
theorem norm_actualVarpi_eq_norm_lam (hh : 0 < h) (hcop : p.Coprime (P.q₁ D.towerExp))
    (hp_d : p ≠ P.d) (τ : D.Φ) (hper : (ERH.cmFieldWord D.E p).g^[h] (Φ τ) = Φ τ)
    {dbar : ℕ → ℕ} (hd1 : ∀ n < h, n ∉ P.frobExitSet D.towerExp p τ → dbar n = 1)
    (hd0 : ∀ n < h, n ∈ P.frobExitSet D.towerExp p τ → dbar n = 0) {t : ℕ → ℂ_[p]}
    (ht : ∀ r < h, 0 < dbar r →
      ‖t r‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) r : ℚ) : ℝ)))
    {emb : Coord h dbar → D.Φ}
    (hemb : ∀ x : Coord h dbar, Φ (emb x) = (ERH.cmFieldWord D.E p).g^[(x.1 : ℕ)] (Φ τ))
    (x : Coord h dbar) :
    ‖actualVarpi D p hcop hp_d (emb x)‖ = ‖lam t (p : ℂ_[p]) x‖ := by
  obtain ⟨s, i, hi⟩ := x
  have hs : 0 < dbar s := lt_of_le_of_lt (Nat.zero_le i) hi
  have hle : dbar s ≤ 1 := by
    by_cases hx : (s : ℕ) ∈ P.frobExitSet D.towerExp p τ
    · rw [hd0 _ s.2 hx]
      exact Nat.zero_le 1
    · rw [hd1 _ s.2 hx]
  have hi0 : i = 0 := by omega
  subst hi0
  rw [norm_actualVarpi_eq_carryWeight_iterate hh hcop hp_d τ _ hper (s : ℕ) (hemb _) hd1 hd0]
  change _ = ‖t (s : ℕ) * (p : ℂ_[p]) ^ (0 : ℕ)‖
  rw [pow_zero, mul_one]
  exact (ht s s.2 hs).symm

end Scales

end ERH.GeometricSuppliers
