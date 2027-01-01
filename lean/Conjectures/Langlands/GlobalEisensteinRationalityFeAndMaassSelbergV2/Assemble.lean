import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Modulus

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN IsDedekindDomain ConstantTerm
open scoped Classical ComplexConjugate
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)] {m q : ℕ} {v : HeightOneSpectrum R → ℕ}
  {u : (Adele R S F)ˣ} {K : Subgroup (Big m (Adele R S F))}
  {h : Big m (Adele R S F) → ℤ} {W : Big m (Adele R S F) → ℂ}
  {U : Bool → Submodule ℂ (Big m (Adele R S F) → ℂ)}

lemma weight_formula (hq : 1 < q) (m : ℕ) (n : ℤ) (b : ℂ)
    (he : 1 = b * ((q : ℂ) ^ (-(-((m : ℂ)/2)))) ^ n) :
    b = rho q m ^ n := by
  rw [neg_neg] at he
  rw [rho,Complex.cpow_neg,inv_zpow]
  exact eq_inv_of_mul_eq_one_left he.symm

lemma exists_place {t : HeightOneSpectrum S → ℕ} (hd : 0 < delta t) : Nonempty (HeightOneSpectrum S) := by
  by_contra! hh
  have : IsEmpty (HeightOneSpectrum S) := hh
  simp [delta] at hd

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
theorem build [Infinite F]
    (hq : 1 < q) (hp : ProductFormula v (weight (S := S) q) F)
    (hd : 0 < delta (weight (S := S) q)) (hr : finiteResidues R)
    (hs : ∀ I : Ideal S, I ≠ ⊥ → ∃ n : ℕ, I.absNorm = q ^ n)
    (ha : partProperty R S F) (hu : uniformScale u) (hm : 1 ≤ m)
    (hk : K ≤ compactGroup (integers R S F) (m+m))
    (hK : (K.subgroupOf (compactGroup (integers R S F) (m+m))).FiniteIndex)
    (hc : coordinates v (weight (S := S) q) h) (hw : ∀ g, W g = rho q m ^ h g)
    (χ : Bool → (Adele R S F)ˣ →* ℂˣ)
    (hχ : ∀ e a, ‖(χ e a : ℂ)‖ = 1)
    (hU : ∀ e, U e = sectionSpace (AdelicHN.diag R S) K (blk m) (χ e) (χ (!e)))
    {tw : Family (Big m (Adele R S F))}
    (B : input (AdelicHN.diag R S) K h W U tw) :
    let G := Big m (Adele R S F)
    let φ : F →+* Adele R S F := AdelicHN.diag R S
    ∃ (D' : Type) (_ : AddCommGroup D') (_ : Module ℂ D')
      (Y : Slices D' G h W U),
      (∀ e f, f ∈ U e → ∀ n g, Y.E (Y.packet f n) g = coeffAt h (index φ m) tw f g n) ∧
      (∀ x g, mean (fun j => Y.E x (Slices.shifts (gamma φ m) K g j)) = W g * (Y.view x g + Y.M x g)) ∧
      (∀ x, ShiftSpace.autoLaws (gamma φ m) K (Y.E x)) := by
  intro G φ
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have := exists_place hd
  have := base_infinite S F
  have nontriv : Nontrivial (Adele R S F) := by
    obtain ⟨p⟩ := exists_place hd
    exact ⟨0,1,fun e => zero_ne_one (α := p.adicCompletion F)
      (by simpa only [map_zero,map_one] using congrArg (placeInf p (R := R) (F := F)) e)⟩
  let w := weight (S := S) q
  have fs := finite_of_powers hq hs
  have cc := ad_coding hr fs (F := F)
  have ap := scale_approx ha hu
  have fin : extraFinite φ K := fun r g =>
    ⟨finite_average cc ap ad_denominators ad_units K hK r g,
      finite_overlap cc ap ad_denominators ad_units K hK r g⟩
  have lim : proper φ K := finite_stabilizer hp hd hq hs hk
  have sec (e : Bool) (f) (hf : f ∈ U e) : SectionData φ K f :=
    section_props (Z := blk m) (fun _ _ => rfl) (hχ e) (hχ (!e)) f ((hU e) ▸ hf)
  have cov (e : Bool) (f) (hf : f ∈ U e) (z t) (g : G) :
      f (blk m z t * g) = (χ e z : ℂ) * (χ (!e) t : ℂ) * f g := by
    rw [hU] at hf
    exact hf.2.2.2.1 z t g
  have L : Level φ K h W U := {
    fac := fun a b e => by rw [hw,hw,e]
    sec := sec
    para := fun _ e => hc.para hp e
    rad := fun _ e => hc.rad e
    right := fun _ e g => hc.right g (hk e)
    small := fun _ _ _ ht _ e => hc.small ht e
    scalar := hc.scalar
    phase := by
      intro z
      refine ⟨(χ false z : ℂ) * (χ true z : ℂ),fun e f hf g => ?_⟩
      rw [central_pair,show pair (central m z) (central m z) = blk m z z from rfl,cov e _ hf]
      cases e
      · rfl
      · exact congrArg (· * f g) (mul_comm _ _)
    fin := fun r b _ _ g => finite_small cc ap ad_denominators ad_units K hK r b g }
  let s := balancedScale hc hu hd hm U χ (fun e => hχ e u) cov
  have rev (e : Bool) : s.a (!e) = (s.a e)⁻¹ := by
    change (χ (!e) u : ℂ) * (χ (!(!e)) u : ℂ)⁻¹ = ((χ e u : ℂ) * (χ (!e) u : ℂ)⁻¹)⁻¹
    rw [Bool.not_not,mul_inv,inv_inv,mul_comm]
  exact realize L B lim fin (modulus_law hq hp hd hr hs ha hu hk hK hc hw)
    χ hU s rev u rfl (degreeBand hp hu hd hm hk)
    (degreeGrid hp hu hd hm hk hK hc ha (lattice_reduction v w m hp hd hr fs ha hu) s sec)
    (degreeMotion hp hu hd hm hk s rfl)

end
end Packet.Cuspidal