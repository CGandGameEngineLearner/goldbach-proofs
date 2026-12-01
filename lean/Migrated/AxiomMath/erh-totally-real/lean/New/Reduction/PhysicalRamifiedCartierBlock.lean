import New.Reduction.PhysicalRamifiedCartierCoordinates
import New.Derivatives.Divisibility.AuxPrimeDiagonalCharacter

/-! # The ramified block of the signed physical frame at Cartier scales -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.MarkedFrame New.Raynaud
open NumberField MvPowerSeries ERH.AuxPrimeMarked ERH.AuxPrimeDieudonne ERH.AuxPrimeRamified
open scoped Classical

namespace ERH.JointStageRealization

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

private theorem rescale_natQuotient {I : Type} {p : ℕ} [Fact p.Prime]
    {F : MvPowerSeries I ℂ_[p]} (unit : constantCoeff F = 1) (a : I → ℂ_[p]) (n : ℕ) :
    rescale a (rescale (fun _ ↦ (n : ℂ_[p])) F * (F.invOfUnit 1) ^ (n ^ 2)) =
      rescale (fun _ ↦ (n : ℂ_[p])) (rescale a F) * ((rescale a F).invOfUnit 1) ^ (n ^ 2) := by
  have hF : constantCoeff (rescale a F) = 1 := (constantCoeff_rescale_mv _ _).trans unit
  have inv : rescale a (F.invOfUnit 1) = (rescale a F).invOfUnit 1 := by
    apply (isUnit_iff_constantCoeff.mpr (hF ▸ isUnit_one)).mul_left_cancel
    rw [← map_mul, mul_invOfUnit _ 1 unit, map_one, mul_invOfUnit _ 1 hF]
  rw [map_mul, map_pow, inv, rescale_rescale, rescale_rescale, mul_comm a]

/-- The integer-multiplication quotient of the signed frame is integral at every local
tuple of the marked radii. One complex disk suffices for all these local choices. -/
theorem physicalRamifiedNatQuotient (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (t : P.Φ s → ℂ_[P.d])
    (ht : ∀ i, ‖t i‖ = (P.d : ℝ) ^ (-((numer P s i : ℝ) / denom P s))) (n : ℕ) :
    let R := (JointStageRealization.exists_physical P s).choose
    let θ := killCompl (ramBlockEmb P s true) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let F := θ.rescale (fun q ↦ t q.val)
    rescale (fun _ ↦ (n : ℂ_[P.d])) F * (F.invOfUnit 1) ^ (n ^ 2) ∈ seriesToCp.range := by
  intro R θ F
  let G := canonicalCMStage P s
  let B := rename (fun j : P.Φ s ↦ (j, ())) (R.model.U.map R.model.K.val.toRingHom)
  obtain ⟨r,hr⟩ := exists_complex_scales P s
  obtain ⟨D, inside, read, _⟩ := physicalAuxiliarySignedDisk P s r (fun i ↦ (hr i).2)
  obtain ⟨_,_,_,_,_,embedding,_⟩ := VacuumDescent.CubicalFibreModel.physicalIntegralModel_globalProjectivePower P s
  let : HasProjEmbedding (G.principal.model G.parallelogram).group.hom := ⟨embedding⟩
  have hnz (i) : r i ≠ 0 := by
    have pos : 0 < ‖ιₚ (r i)‖ := (hr i).2.symm ▸ Real.rpow_pos_of_pos (by exact_mod_cast P.d_prime.pos) _
    exact fun h ↦ (norm_pos_iff.1 pos) (by rw [h,map_zero])
  have full := G.chart.ramBlock_nat_mul_quotient_mem_of_originDisk_all G.principal.section
    G.principal.isSection r hnz B D (canonicalCMStage_originIdx P s) inside read n
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,one,_,_⟩ := physicalAuxiliaryCMComparison P s
  have cc : constantCoeff (R.model.U.map R.model.K.val.toRingHom) = 1 := by
    apply ιₚ.injective
    rw [map_one, ← constantCoeff_map, MvPowerSeries.map_map]
    exact one
  have b₀ : constantCoeff B = 1 := (constantCoeff_rename _ _).trans cc
  have normalized : (rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ =
      R.model.U.map (ιₚ.comp R.model.K.val.toRingHom) := by
    rw [b₀, inv_one, one_smul, show B = _ from rfl, rename_rename]
    change (rename id _).map ιₚ = _
    rw [rename_id_apply, MvPowerSeries.map_map]
  dsimp only at full
  rw [normalized] at full
  have θ₀ : constantCoeff θ = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, show θ = _ from rfl, coeff_killCompl,
      Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply]
    exact one
  rw [← rescale_natQuotient θ₀ (fun q ↦ ιₚ (r q.val)) n] at full
  dsimp only [F]
  rw [← rescale_natQuotient θ₀ (fun q ↦ t q.val) n]
  apply mem_range_seriesToCp_iff.mpr
  intro d
  have bound := (mem_range_seriesToCp_iff.mp full) d
  simpa only [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow, ht, fun i ↦ (hr i).2] using bound

private theorem scalar_weight_degree {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I]
    (hp3 : 3 ≤ p) (d : I →₀ ℕ) (nz : d ≠ 0)
    (weight : monomialCharacter (ramDiagWeight p) d = ramDiagNorm p) :
    d.degree = 2 ∨ d.degree = p + 1 ∨ 2 * p ≤ d.degree := by
  rcases ramDiag_degree_eq_two_or_ge p hp3 d nz weight with h | hi
  · exact Or.inl h
  right
  obtain ⟨a,gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ord : orderOf a = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers gen, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have eqn := DFunLike.congr_fun weight a
  have power : a ^ d.degree = a ^ 2 := by
    apply teichmullerZMod_injective p
    simpa only [map_pow, monomialCharacter, ramDiagWeight, ramDiagNorm, Finsupp.prod,
      MonoidHom.pow_apply, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, MonoidHom.coe_mk,
      OneHom.coe_mk] using eqn
  have congruence : d.degree ≡ 2 [MOD p-1] := ord ▸ pow_eq_pow_iff_modEq.mp power
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (by omega : 2 ≤ d.degree)).1 congruence.symm
  by_cases small : q ≤ 1
  · interval_cases q <;> simp_all <;> omega
  · right
    have := Nat.mul_le_mul_left (p-1) (show 2 ≤ q by omega)
    omega

/-- On the separated chart of the selected physical model, a Cartier reading of its
scaled coordinates yields the two weighted ramified rows, at those same scales. -/
theorem physicalWeightedRamifiedBlock (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (t : P.Φ s → ℂ_[P.d])
    (ht : ∀ i, ‖t i‖ = (P.d : ℝ) ^ (-((numer P s i : ℝ) / denom P s)))
    (Y : Row (ramBlock P s) true → MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d))
    (zero : ∀ j, constantCoeff (Y j) = 0)
    (frob : ∀ j, C (auxPrimePiRam P.d) ∣ Y j - (X j + Y ((ramBlockPermG P s).symm j) ^ P.d))
    (equiv : ∀ (η : auxFullTorus P s) j,
      rescale (fun i ↦ (embAuxTorusWeight P s (Φ i.val) η : ℂ_[P.d])) (seriesToCp (Y j)) =
        (embAuxTorusWeight P s (Φ j.val) η : ℂ_[P.d]) • seriesToCp (Y j))
    (scaled : ∀ j : Row (ramBlock P s) true, rescale (fun i ↦ t i.val)
      (killCompl (ramBlockEmb P s true) ((physicalRamifiedCartierUnit P s).choose j.val)) =
      t j.val • seriesToCp (Y j)) :
    let R := (JointStageRealization.exists_physical P s).choose
    let θ := killCompl (ramBlockEmb P s true) (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let g := ramBlockPermG P s
    let m := ramBlockPermM P s
    ∃ (W Ξ : MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d))
      (c d : Row (ramBlock P s) true → valRingCp P.d),
      constantCoeff W = 1 ∧ constantCoeff Ξ = 0 ∧
      rescale (fun j ↦ t j.val) θ = seriesToCp W *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ) ∧
      C (auxPrimePiRam P.d) ∣ Ξ - ((∑ j, c j • (2 • (frobeniusArtinSeries g j * frobeniusArtinSeries g (m j))
        - X j * X (m j))) + ∑ j, d j • (frobeniusArtinSeries g j * frobeniusArtinSeries g (g.symm (m j)) ^ P.d)) := by
  intro R θ g m
  obtain ⟨_, _, _, H, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁, bound, quad, mul⟩ := (physicalRamifiedCartierUnit P s).choose_spec
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,one,_,_⟩ := physicalAuxiliaryCMComparison P s
  have θ₀ : constantCoeff θ = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, show θ = _ from rfl, coeff_killCompl,
      Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply]
    exact one
  have rad (j : Row (ramBlock P s) true) : ‖t j.val‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))) := by
    rw [ht, radius_eq_of_ram P s (by simpa [ramBlock] using j.property)]
  let tR (j : Row (ramBlock P s) true) := t j.val
  have scaledOne : constantCoeff (rescale tR θ) = 1 := (constantCoeff_rescale_mv tR θ).trans θ₀
  have multiplicative (n : ℕ) : rescale (fun _ ↦ (n : ℂ_[P.d])) (rescale tR θ) *
      ((rescale tR θ).invOfUnit 1) ^ (n^2) ∈ (seriesToCp (p := P.d)).range :=
    physicalRamifiedNatQuotient P s t ht n
  have off := offCharacter_integral_of_nat_mul_quotient (R := Row (ramBlock P s) true) (p := P.d)
    (Θ := rescale tR θ) (three_le_d P) scaledOne (fun n _ ↦ multiplicative n)
  have nofixed (j : Row (ramBlock P s) true) : m j ≠ j := by
    intro hj
    have h := congrArg (fun z : Row (ramBlock P s) true ↦ (P.placeCoord s z.val : ZMod (P.q₁ s))) hj
    change (P.placeCoord s (P.partner s P.d 0 j.val) : ZMod (P.q₁ s)) = _ at h
    rw [P.placeCoord_partner s (P.coprime_q₁_d s).symm, pow_zero, neg_mul, one_mul] at h
    have hz : (2 : ZMod (P.q₁ s)) * (P.placeCoord s j.val : ZMod (P.q₁ s)) = 0 := by linear_combination -h
    have two := (P.placeCoord s j.val).isUnit.mul_right_cancel (show _ = _ from hz.trans (zero_mul _).symm)
    have hd := (ZMod.natCast_eq_zero_iff 2 (P.q₁ s)).1 (by exact_mod_cast two)
    have large : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  refine exists_ramified_block_of_similitude_and_cubical P s g m
    (fun j ↦ Subtype.ext (partner_zero_involutive P s j.val)) nofixed
    (ramDiagWeight P.d) (ramDiagNorm P.d) (scalar_weight_degree (three_le_d P))
    (fun _ ↦ by ext a; simp [ramDiagWeight, ramDiagNorm, sq]) ?_ rad θ₀ off Y zero frob ?_ H h₁
    (mul _ Y scaled) (fun d pos lt ↦ bound d (Nat.not_dvd_of_pos_of_lt pos lt))
    (fun i j h _ ↦ quad i j h) ?_
  · intro j
    ext a
    have per : a ^ (P.d - 1) = 1 := by
      rw [← Nat.totient_prime P.d_prime, ← ZMod.card_units_eq_totient, pow_card_eq_one]
    have fixed : a ^ P.d = a := by
      calc a ^ P.d = a ^ ((P.d - 1) + 1) := by rw [Nat.sub_add_cancel P.d_prime.pos]
           _ = a := by rw [pow_succ, per, one_mul]
    simp [ramDiagWeight, ramDiagNorm, ← map_pow, fixed, sq]
  · intro a j
    obtain ⟨η,hη⟩ := auxFullTorus_diagonal P s a
    simpa only [ramDiagWeight,hη] using equiv η j
  · intro d degree _ _
    apply bound
    rw [degree, Nat.dvd_add_right (dvd_refl P.d)]
    exact P.d_prime.not_dvd_one

end ERH.JointStageRealization
