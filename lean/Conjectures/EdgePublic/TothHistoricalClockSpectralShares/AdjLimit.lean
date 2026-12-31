import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjApprox

noncomputable section
namespace HC10.Adj
open MeasureTheory Filter Topology Finset
open scoped Classical
variable {A : ℕ → Type} [∀ l, MeasurableSpace (A l)] {m : ℕ → ℕ}
  (μ : ∀ l, Fin (m l) → Measure (A l)) [∀ l j, IsProbabilityMeasure (μ l j)]
  (e : ∀ l, A l) (u : ∀ l, Fin (m l) → ℝ) (D : ℕ → ℝ)
  {M t : ℝ} {δ : ℕ → ℝ} (f : ∀ l, ℕ → Vec (m l) (A l) → ℝ)

theorem gen_limit (he : ∀ l, MeasurableSet ({e l} : Set (A l)))
    (hf : ∀ l n, Measurable (f l n)) (bf : ∀ l n x, |f l n x| ≤ 1)
    (hp : ∀ l, 0 < D l) (hd : Tendsto D atTop atTop)
    (hu : ∀ l j, 0 ≤ u l j ∧ u l j ≤ M) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (ho : ∀ l, ∑ j, occ (μ l) (e l) j ≤ D l)
    (hδ : ∀ l j, occ (μ l) (e l) j ≤ δ l) (hl : Tendsto δ atTop (𝓝 0))
    (hw : Tendsto (fun l => total (μ l) (u l) (D l) (e l)) atTop (𝓝 t))
    (hup : ∀ n, Tendsto (fun l => ∫ x, |W (u l) (D l) (up (μ l) (e l) (f l n)) x -
      t*f l (n+1) x| ∂Measure.pi (μ l)) atTop (𝓝 0))
    (hbal : ∀ n, Tendsto (fun l => ∫ x, (f l (n+1) x)^2 - f l n x * f l (n+2) x
        ∂Measure.pi (μ l)) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun l => ∫ x, |gen (μ l) (u l) (D l) (f l n) x -
       2*t*(f l n x - f l (n+1) x)| ∂Measure.pi (μ l)) atTop (𝓝 0) := by
  let L := max M t
  have hL : 0 ≤ L := hM.trans (le_max_left _ _)
  have hb (l k) : Bd (f l k) := ⟨hf l k,1,bf l k⟩
  have hq := (tendsto_const_nhds (x:=M^2)).div_atTop hd
  have hlim := (((((hup n).const_mul (2*L)).add
    ((hup (n+1)).const_mul (2*L))).add ((hbal n).const_mul (2*t^2))).add hq).sqrt
  simp only [mul_zero,add_zero,Real.sqrt_zero] at hlim
  have hdn : Tendsto (fun l => ∫ x, |W (u l) (D l) (dn (μ l) (e l) (f l n)) x -
      t*f l (n+1) x| ∂Measure.pi (μ l)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun l => ?_) hlim
    apply Real.le_sqrt_of_sq_le
    exact (mean_square _
      ((W_bd _ _ (dn_bd _ (he l) (hb l n))).sub ((hb l (n+1)).cm t))).trans
      (cross_bound _ _ _ hL (he l) (hb l n) (hb l (n+1)) (hb l (n+2)) (bf l n)
        (bf l (n+1)) (hp l) (hu l) (ho l) ht (le_max_left _ _) (le_max_right _ _))
  have hlim' := (((hq.sqrt.add ((hw.sub_const t).abs.const_mul 2)).add
    (hup n)).add hdn).add ((hl.const_mul 2).mul hw)
  simp only [mul_zero,add_zero,Real.sqrt_zero,sub_self,abs_zero,zero_mul] at hlim'
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun l => approx _ _ _ (t:=t) (he l) (hb l n) (hb l (n+1)) (bf l n)
      (hp l) (hu l) (ho l) hM (hδ l)) hlim'
end HC10.Adj
end
