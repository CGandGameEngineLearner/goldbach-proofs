import GaussianModel.RankTwo.Automorphic.Eigenforms.RationalMatrices
import GaussianModel.RankTwo.Automorphic.Eigenforms.Smoothing
noncomputable section
namespace Automorphic.Forms
open NumberField RankTwoForms RankTwoForms.Lattices RankTwoForms.Statement
open GaussianFoundations.Ideles hiding Adele
open Matrix.GeneralLinearGroup (map upperRightHom)
private theorem eigen_finish (χ : AddChar LogLeg Circle) (c : Continuous χ) (b : RayPrime → ℂ) (ψ : Lattices.Lat → ℂ) (C : ℝ) (Λ Λ' : Lattices.Lat) (o : Continuous ψ) (h : ∀ X, ‖ψ X‖ ≤ C) (n : ψ Λ ≠ ψ Λ') (e : ∀ p X, hecke p ψ X = χ p.leg.log * b p * √p.1 * ψ X) : ∃ (φ : Form) (θ : AddChar LogLeg Circle), Continuous θ ∧ ∀ p : RayPrime, (φ.a p : ℂ) * θ p.leg.log = b p := by obtain ⟨φ, k⟩ := form_of_complex (a := fun p => χ p.leg.log * b p) o h n e; refine ⟨φ, χ⁻¹, c.comp continuous_neg, fun p => ?_⟩; rw [k p, mul_right_comm, AddChar.inv_apply', ← Circle.coe_mul]; simp
variable {f : Eigenform Fld} {ε : Option (Fin datum.k) → Circle} {φ : GA Fld → ℂ} {g : G}
private theorem eigen_infinite_continuous : Continuous infinite := by have c : Continuous fun g : G => (infinite g).1 := continuous_matrix fun i j => continuous_toMixed.comp (continuous_entry i j).fst; exact Units.continuous_iff.2 ⟨c, (c.comp continuous_inv).congr fun g => by rw [← map_inv infinite]; rfl⟩
theorem exists_basis (Λ : Lattices.Lat) : ∃ g ∈ IdentityComponent, g = Λ := ⟨_, (exists_mul_mem_identityComponent (basis Λ)).choose_spec, by simp⟩
private theorem eigen_infinite_upper (y : Arch) : infinite (upper (-y, 0)) = upperRightHom (-toMixed y) := Units.ext (Matrix.ext (by simp [infinite_apply]))
def onLat (φ : GA Fld → ℂ) (Λ : Lattices.Lat) : ℂ := φ (archGL (infinite (exists_basis Λ).choose)⁻¹)
private theorem eigen_upper_mem (y : Arch) : (upper (-y, 0) : G) ∈ IdentityComponent := mem_identityComponent_iff_atLevel_eq_one.2 (by entries [])
theorem snd_entry (m : g ∈ IdentityComponent) (i j) : (g i j).2 = ((1 : G) i j).2 := congrArg (·.1 i j) ((mem_identityComponent_iff_atLevel_eq_one.1 m).trans (mem_identityComponent_iff_atLevel_eq_one.1 (one_mem _)).symm)
private theorem eigen_root_square : (rootUnit .mu).1 * (rootUnit .mu).1 = mixedEmbedding Fld (auxMu : Fld) := by rw [coe_rootUnit, ← map_mul, ← Prod.fst_mul, Leg.root_mul_self, Leg.val_mu]; exact toMixed_toArch _
section
variable (O : AtkinLehnerOldform f datum.aux ε .univ φ) (d : f.level ∣ datum.N) (e : f.ω (archIdele (rootUnit .mu)) * ∏ i, ε i = 1)
include O d e
private theorem eigen_bound : ∀ Λ : Lattices.Lat, ‖onLat φ Λ‖ ≤ O.bounded.choose := fun Λ => O.bounded.choose_spec (archGL (infinite (exists_basis Λ).choose)⁻¹)
theorem onLat_mk (m : g ∈ IdentityComponent) : onLat φ g = φ (archGL (infinite g)⁻¹) := by
  obtain ⟨k, q⟩ := (exists_basis g).choose_spec
  obtain ⟨A, l, K⟩ := exists_lifts e (QuotientGroup.eq.1 q.symm)
  have := l.apply O d (snd_entry (mul_mem (inv_mem m) k)) (map_one _) (by simp) (by simpa only [map_one, inv_one, one_mul]) g
  rwa [mul_inv_cancel_left, mul_one, Circle.coe_one, one_mul] at this
private theorem eigen_lat_cont : Continuous (onLat φ) := by have c : ContinuousOn (fun g : G => onLat φ g) IdentityComponent := (O.continuous.comp (continuous_archGL.comp eigen_infinite_continuous.inv)).continuousOn.congr fun _ => onLat_mk O d e; apply continuous_iff_continuousAt.2; intro Λ; obtain ⟨g, m, rfl⟩ := exists_basis Λ; exact QuotientGroup.isOpenQuotientMap_mk.continuousAt_comp_iff.1 (c.continuousAt (isClopen_identityComponent.2.mem_nhds m))
theorem hecke_onLat (p Λ) : hecke p (onLat φ) Λ = phase f ε p.leg.log * (f.α p.ideal + f.β p.ideal) * √p.1 * onLat φ Λ := by
  classical
  obtain ⟨g, m, rfl⟩ := exists_basis Λ
  have n := norm_gen p p.ideal
  rw [ite_eq_left rfl, auxPow, count_outside fun _ => plain p _, add_zero, zpow_neg_one] at n
  obtain ⟨P, q⟩ : IsUnit (p.gen : Fld) := by simp
  have o : ¬p.ideal.asIdeal ∣ f.level := fun k => p.asIdeal.one_notMem <| by
    rw [show (1 : FldInt) = p.gen - (p.gen - 1) by ring]; exact Ideal.sub_mem _ p.gen_mem (Ideal.le_of_dvd (k.trans d) (datum.dvd_gen _))
  obtain ⟨A, l, K⟩ := exists_lifts_diagonalGL_mul (f := f) (ε := ε) p q
  have key {h t B u} (l : Lifts f ε h (t * B) u) (K : ∀ v, Plain v → loc v B ∈ localLevel v ⊤) (T : ∀ v ≠ p.ideal, Plain v → loc v t ∈ localLevel v ⊤) :
      onLat φ (g * h : G) = u * φ (archGL (infinite g)⁻¹ * localGL p.ideal (loc _ t)) := by
    obtain ⟨γ, k⟩ := exists_mul_mem_identityComponent h
    obtain ⟨C, r, L⟩ := exists_lifts e (ofInt_mem γ)
    rw [← mul_one u, ← (l.mul r).apply O d (snd_entry k) (arch_localGL _) (fun v a => ev_localGL_ne (by rintro rfl; exact a.elim (· (plain p)) o) _) fun v a => ?_,
      ← onLat_mk O d e (mul_mem m k)]
    · simp [← mul_assoc]
    rw [mul_assoc, map_mul, map_mul, ← mul_assoc]
    refine mul_mem ?_ (mul_mem (K v a) (L v a))
    obtain rfl | n := eq_or_ne v p.ideal
    · simp
    · simpa [n] using T v n a
  have D v (n : v ≠ p.ideal) (a : Plain v) : loc v (diagonalGL 1 P) ∈ localLevel v ⊤ ∧ loc v (diagonalGL P 1) ∈ localLevel v ⊤ := by
    have := norm_gen p v
    rw [ite_eq_right n.symm, auxPow, count_outside fun _ => a _, ← q] at this
    rw [loc]; generalize algebraMap Fld (v.adicCompletion Fld) = t at this
    constructor <;> apply mem_localLevel_of_det <;> simp [this, -Valued.toNormedField.norm_le_one_iff]
  have r {x y} : Ideal.Quotient.mk p.ideal.asIdeal x = Ideal.Quotient.mk _ y ↔ p.residue x = p.residue y := by
    rw [Ideal.Quotient.eq, ← p.ideal_split, p.split.mem_ideal, map_sub, sub_eq_zero]; rfl
  have := O.hecke (fun i _ => plain p i) (hecke_rational f o (q ▸ n) (r := fun i : Fin p => (i : ℕ))
    ⟨fun i j e => Fin.ext (CharP.natCast_injOn_Iio (ZMod p.1) p.1 i.2 j.2 (by simpa using r.1 e)),
      Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨⟨_, (p.residue x).val_lt⟩, r.2 (by rw [map_natCast]; simp)⟩⟩) (archGL (infinite g)⁻¹)
  rw [pnorm, p.absNorm_ideal, ← onLat_mk O d e m, mul_comm (√p.1 : ℂ)] at this
  rw [mul_assoc _ (_ + _), mul_assoc _ (_ * _), ← this, hecke_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc g, ← one_mul (phase f ε _)]
  cases i with
  | none =>
    refine key (B := mirror * A) ?_ (fun v a => map_mul (loc v) .. ▸ mul_mem (mirror_mem a) (K v a)) fun v n a => (D v n a).1
    convert (lifts_fricke e).mul l using 1; rfl
    rw [← mul_assoc, ← mul_assoc]; congr 1; simp [Units.ext_iff, mirror]; exact mul_comm ..
  | some i =>
    refine key (B := A) ?_ K fun v n a => ?_
    · convert (lifts_ofSL (γ := upper (i : ℕ)) (by simp [mem_Γ₀])).mul l using 1; rfl
      rw [← mul_assoc, Option.elim]; congr 2; ext a b; fin_cases a <;> fin_cases b <;> simp
    · rw [Option.elim, map_mul, map_upper]; exact mul_mem (upper_mem_localLevel (absAt_top (v := v) ▸ norm_int_le v _)) (D v n a).2
private theorem eigen_ne (y : Arch) (n : φ (archGL (upperRightHom (toMixed y))) ≠ φ 1) : onLat φ (upper (-y, 0) : G) ≠ onLat φ (1 : G) := by rwa [onLat_mk O d e (one_mem _), onLat_mk O d e (eigen_upper_mem y), eigen_infinite_upper, AddChar.map_neg_eq_inv, inv_inv, map_one, inv_one, map_one]
end
set_option maxHeartbeats 500000 in private theorem eigen_start (N : Normalised f) (d : f.level ∣ datum.N) : ∃ (ε : Option (Fin datum.k) → Circle) (φ : GA Fld → ℂ), AtkinLehnerOldform f datum.aux ε .univ φ ∧ f.ω (archIdele (rootUnit .mu)) * ∏ i, ε i = 1 ∧ ∃ y : Arch, φ (archGL (upperRightHom (toMixed y))) ≠ φ 1 := by obtain ⟨ε, φ, O, e, y, n⟩ := exists_fixed (F := Fld) (f := f) (𝔠 := datum.aux) (μ := auxMu) N datum.aux_injective datum.span_mu auxMu_ne_zero (Ideal.le_of_dvd d datum.mu_mem) (r := rootUnit .mu) eigen_root_square; obtain ⟨x, hx⟩ := toMixed_surjective y; exact ⟨ε, φ, O, e, x, by rw [hx]; exact n⟩
set_option maxHeartbeats 500000 in theorem exists_form (N : Normalised f) (d : f.level ∣ datum.N) :
    ∃ (φ : Form) (θ : AddChar LogLeg Circle), Continuous θ ∧ ∀ p : RayPrime, (φ.a p : ℂ) * θ p.leg.log = (f.α + f.β) p.ideal := by
  obtain ⟨ε, φ, O, e, y, n⟩ := eigen_start N d
  refine eigen_finish
    (phase f ε)
    (continuous_phase (f := f) (ε := ε))
    (fun p => (f.α + f.β) p.ideal)
    (onLat φ)
    O.bounded.choose
    (upper (-y, 0) : G)
    (1 : G)
    (eigen_lat_cont O d e)
    (eigen_bound O d e)
    (eigen_ne O d e y n)
    ?_
  intro p X
  exact hecke_onLat O d e p X

end Automorphic.Forms

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
