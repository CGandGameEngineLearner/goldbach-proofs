module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SubsetConvexHullLast

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ} {L : ℝ}

def cMFieldProperties_5 (x : κ → PartitionPath BinaryIndex) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : SetoidCarrier_2 κ E (UniformDyadicSample I j)
  | none => ⊥
  | some q => Setoid.ker (UniformDyadicSample.lab (x q.1 q.2))

def cMFieldProperties_7 (R : SetoidCarrier_2 κ E Ω) (x' : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : SetoidCarrier_2 κ E (Ω × UniformDyadicSample I j) := fun q =>
  (R q).prod (cMFieldProperties_5 (fun _ => x') I E j q)

theorem iffIff_15 {R : SetoidCarrier_2 κ E Ω} {x' : PartitionPath BinaryIndex} {q} {a b : Ω × UniformDyadicSample I j} :
    cMFieldProperties_7 R x' I j q a b ↔ R q a.1 b.1 ∧ cMFieldProperties_5 (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem powLeLog_25 (hj : #I ≤ j) : submoduleRatFunc I j * derivMemW j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixAckData I)) := by
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  have h1 : Fintype.card (UniformDyadicSample I j) ≤ Fintype.card (MatrixAckData I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : UniformDyadicSample I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : submoduleRatFunc I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [derivMemW, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : PartitionPath BinaryIndex}

theorem tendstoGtLog_7 (he : CoeffCondition E n e) (hx : x'.IsNonnegativeFiltration) (hE : RenamingCondition_2 x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : UniformDyadicSample I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', cMFieldProperties_5 (fun _ => x') I E j q ω ω' ↔
        ∀ k, inlInr_44 q ∈ rootIff_4 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * derivMemW j / 2 * Real.log (N k) = ioiLogUniv x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → SamplePartition BinaryIndex := Fin.snoc (α := fun _ => SamplePartition BinaryIndex) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have hMonotoneIdentity : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ coordinatePartition I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := derivationIdentity hj Y hMonotoneIdentity h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (inlMemRootIff _))⟩
    · obtain ⟨α, rfl⟩ := he.submatrixIdentity_5 ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (inrIff_6 (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => logUniv_2 (Y m) I j) (by rw [hl, logUnivEqZero])
    rw [succIdentity hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem RealDepData.matrixDepLeLast (C : RealDepData ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : SetoidCarrier_2 κ E Ω)
    (hC : InlVleftCondition C.φ j L) (he : CoeffCondition E n e) (hL : 0 < L) (hx : x'.IsNonnegativeFiltration) (hE : RenamingCondition_2 x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.matrixDep_2 (cMFieldProperties_7 R x' I j) β = C.matrixDep_2 R fun i => β i + γ) ∧ L * submoduleRatFunc I j + ioiLogUniv x' I j ≤ γ ∧
      γ ≤ L * submoduleRatFunc I j + ioiLogUniv x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I)) / L := by
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  obtain ⟨N, fr, hfr, hA⟩ := tendstoGtLog_7 (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have differentiableOnEqExp (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : submoduleRatFunc I j = ∑ k, Real.log (N k) := by
    rw [submoduleRatFunc, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (rootIff_4 E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.matrixDepIdentity (R' := fun q => (cMFieldProperties_7 R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.matrixDepIdentity_2 R N hN _ (fun _ => inlMemRootIff _) (fun q a b => iffIff_15.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.addLeRootIff he hL k).1 (differentiableOnEqExp k)]
  · have h1 : ∑ k, C.φ.g (rootIff_4 E (e k)) * Real.log (N k) ≤
        L * submoduleRatFunc I j + ioiLogUniv x' I j + (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) * submoduleRatFunc I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.addLeRootIff he hL k).2 (differentiableOnEqExp k)]
    have h2 := mul_le_mul_of_nonneg_left (powLeLog_25 hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (MatrixAckData I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) * submoduleRatFunc I j =
        e (Fin.last n) ^ 2 / (4 * L) * (submoduleRatFunc I j * derivMemW j ^ 2) := by ring
    linarith

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
