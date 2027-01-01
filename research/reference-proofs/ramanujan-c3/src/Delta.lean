import Whole
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Module
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A]
    (D : LeviDecomposition A)


open MeasureTheory

theorem whole_delta (h : D.L = ⊤) {δ : D.P →* ℂˣ} (hd : D.HalfModulus δ)
    (p : D.P) : (δ p : ℂ) = 1 := by
  let : MeasurableSpace D.U := borel _
  have : Subsingleton D.U := by rw [whole_radical D h]; infer_instance
  have : Finite D.U := Finite.of_subsingleton
  have : CompactSpace D.U := Finite.compactSpace
  obtain ⟨ha,μ,hμ,he⟩ := hd
  have hz (x : D.U) : x.val = 1 := congrArg Subtype.val (Subsingleton.elim x 1)
  have e : {u : D.U | ∃ x ∈ (Set.univ : Set D.U), u.val = p.val * x.val * p.val⁻¹} =
      Set.univ := by
    ext u
    exact iff_of_true ⟨1,Set.mem_univ _,by rw [hz,hz,mul_one,mul_inv_cancel]⟩ trivial
  have eq := he p Set.univ MeasurableSet.univ
  rw [e] at eq
  have a : ENNReal.ofReal ((δ p : ℂ).re ^ 2) = 1 := by
    apply (ENNReal.mul_left_inj (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (measure_ne_top μ _)).mp
    rw [one_mul,← eq]
  have b := congrArg ENNReal.toReal a
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_one] at b
  apply Complex.ext
  · rw [Complex.one_re]; nlinarith [(ha p).1]
  · exact (ha p).2
