import Conjectures.TriangleLogSaving.Dc06.Coeff

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
-- From our earlier estimate using EstermannAlmostAllPolylog (registry seed contribution).
-- Adapted from BulkCircle in EstermannAlmostAllPolylog (registry seed contribution).
-- Count small positive correlations too, at half the anchored major-arc floor.
open Finset Filter MeasureTheory
open scoped Topology BigOperators Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle
noncomputable section
namespace LongE

def thin (x : ℕ) := (target x).filter (fun n => rep x n ≤ (length x:ℝ)/576)

theorem masked_count {x L D M H : ℕ} {T : ℝ} {A : Set ℝ}
    (hd : D = length x) (hux : L+D+1≤x) (win : ∀ k : ℕ, L<k → k≤L+D+1 → k∈band x)
    (hA : MeasurableSet A) (hT : 0≤T)
    (hmajor : ∀ n∈(Ico (M-H) M) ∩ thin x, (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re)
    (hminor : ∀ t∈Set.Icc (0:ℝ) 1, t∉A → ‖S L D t‖ ≤ T) :
    (((Ico (M-H) M) ∩ thin x).card:ℝ)*((D:ℝ)/576)^2 ≤ T^2 * (((x:ℝ)+1)*(Real.log x)^2) := by
  let Tset := (Ico (M-H) M) ∩ thin x
  let minor (n : ℕ) := ∫ t in (0:ℝ)..1, Aᶜ.indicator (integrand L D n) t
  have hsub : Tset ⊆ range M := fun n hn => mem_range.mpr (mem_Ico.mp (mem_inter.mp hn).1).2
  have hf (n : ℕ) (hn : n∈Tset) : ((D:ℝ)/576)^2 ≤ ‖minor n‖^2 := by
    have hn0 : rep x n ≤ (length x:ℝ)/576 := (mem_filter.mp (mem_inter.mp hn).2).2
    rw [← hd] at hn0
    have hfull := (small (n := n) hux win).trans hn0
    have hcont : Continuous (integrand L D n) := by unfold integrand S primeSum phase; fun_prop
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split hA (hcont.intervalIntegrable 0 1)
    have hRe := congrArg Complex.re hsplit
    rw [Complex.add_re] at hRe
    change _ + (minor n).re = _ at hRe
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hmajor n hn, hfull, hRe, (abs_le.mp (Complex.abs_re_le_norm (minor n))).1]
  have hmoment : (∑ n ∈ range M, ‖minor n‖^2) ≤ T^2 * ∑ k ∈ range (x+1), (ww L D k)^2 := by
    unfold minor integrand
    simp_rw [as_mask _ _ _ hux] at hminor ⊢
    exact WindowBessel.minorFourthMoment x M (ww L D) A T hA hT hminor
  calc
    _ = ∑ _n ∈ Tset, ((D:ℝ)/576)^2 := by simp [Tset]
    _ ≤ ∑ n ∈ Tset, ‖minor n‖^2 := sum_le_sum hf
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (hmoment.trans (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg _)))
theorem win_geometry {e x M : ℕ} (hx : 100≤x) (hsmall : 100*block e x≤x)
    (hJ : ((Ico (M-block e x) M) ∩ thin x).Nonempty) :
    0<start x M ∧ start x M+length x+1≤x ∧ x≤4*start x M ∧
    (∀ k : ℕ, start x M<k → k ≤ start x M+length x+1 → k∈band x) ∧
    ∀ n∈(Ico (M-block e x) M) ∩ thin x, ∃ m : ℕ, n=m+2*(start x M+1) ∧
      m≤length x ∧ length x-m≤block e x+1 := by
  obtain ⟨v,hv⟩ := hJ
  obtain ⟨hi,hh⟩ := mem_inter.mp hv
  have hvI := mem_Ico.mp hi
  have hvT := mem_filter.mp (mem_filter.mp hh).1
  dsimp [start,length] at *
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro k h1 h2
    simp only [band,mem_filter,mem_range]; omega
  · intro n hn
    have hIn := mem_Ico.mp (mem_inter.mp hn).1
    refine ⟨n-2*((M-x/32+1)/2-1+1),?_,?_,?_⟩ <;> omega

private theorem count_algebra (e : ℕ) (x d l c y : ℝ) (hx : 1≤x) (hl : 0<l)
    (hy : 0≤y) (hd : x≤64*d)
    (h : y*(d/576)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2)) :
    y ≤ (2*36864^2*c^2)*x/l^(2*e+18) := by
  have hx0 : 0<x := by linarith
  have hd' : 0≤d := by linarith
  have hp : y*(x/36864)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : x/36864 ≤ d/576) 2) hy).trans h
  rw [le_div_iff₀ (by positivity)]
  have hmax := mul_le_mul_of_nonneg_right (by linarith : x+1≤2*x) (by positivity : 0 ≤ (36864:ℝ)^2*c^2)
  have hL : (l^(e+10))^2 = l^(2*e+18)*l^2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  field_simp at hp
  rw [hL] at hp
  have hpos : (0:ℝ) < l^2 := by positivity
  have h6 : y*l^(2*e+18) ≤ 36864^2*c^2*(x+1) := by
    have h5 : y*l^(2*e+18)*l^2 ≤ 36864^2*c^2*(x+1)*l^2 := by
      calc y*l^(2*e+18)*l^2 = y*(l^(2*e+18)*l^2) := by ring
        _ ≤ 36864^2*c^2*(x+1)*l^2 := hp
    exact le_of_mul_le_mul_right h5 hpos
  linarith only [h6, hmax]

def boundMany (e : ℕ) : ℝ := 2*36864^2*((2:ℝ)^(e+11))^2

theorem fixed_many (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
      ((((Ico (M-block e x) M) ∩ thin x).card:ℝ)) ≤ boundMany e*x/(Real.log x)^(2*e+18) := by
  filter_upwards [eventually_grid e, eventually_major (2*e+36) (by omega), minor_window e,
    eventually_ge_atTop (100:ℕ)] with x hgrid hmaj hmin hx100
  intro M
  let T := (Ico (M-block e x) M) ∩ thin x
  by_cases hT : T.Nonempty
  · obtain ⟨hH,hHx,hsmall,hnum,hxD,hsep,hshort⟩ := grid_bounds e x hgrid
    let L := start x M
    let D := length x
    let Q := cut e x
    obtain ⟨hl,hux,hxL,win,freq⟩ := win_geometry hx100 hsmall hT
    have hD : 0<D := by omega
    have hDL : D≤L := by dsimp [D,length,L] at *; omega
    have hxR : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    let A := GoldbachBlockGeometry.arcs Q D
    have hmajor (n : ℕ) (hn : n∈T) :
        (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re := by
      obtain ⟨m,heq,hmd,hdm⟩ := freq n hn
      have he := (mem_filter.mp (mem_filter.mp (mem_inter.mp hn).2).1).2.1
      have hmd' : (D:ℝ) ≤ (block e x:ℝ)+1+m := by
        exact_mod_cast (show D ≤ block e x+1+m by omega)
      apply hmaj L D n m hxD hl hux heq he hmd hsep
      exact (mul_le_mul_of_nonneg_left (by linarith only [hmd'] : (D:ℝ)-m≤block e x+1) (by positivity)).trans hshort
    have hm := masked_count (A:=A) rfl hux win (GoldbachEstermann.measurable_block_arcs _ _)
      (by positivity : 0≤(2:ℝ)^(e+11)*x/(Real.log x)^(e+10)) hmajor (hmin L D hxL hD hDL hux)
    exact count_algebra e x D _ _ _ hxR hlog (Nat.cast_nonneg _) (by exact_mod_cast hxD) hm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card:ℝ) ≤ _
    rw [he]; simp only [card_empty,Nat.cast_zero]
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    refine div_nonneg (mul_nonneg (by unfold boundMany; positivity) (Nat.cast_nonneg _)) ?_
    exact pow_nonneg hlog.le _

theorem band_many (e : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((thin x).card : ℝ) * (Real.log x)^e ≤ C * x := by
  refine ⟨3000000*4^(e+18)*boundMany e, by unfold boundMany; positivity, ?_⟩
  filter_upwards [fixed_many e, eventually_grid e, eventually_ge_atTop (100:ℕ)] with x hm hg hx100
  obtain ⟨hH,hHx,_,hnum,_,_,_⟩ := grid_bounds e x hg
  have hI : (Ico x (2*x)).filter (fun n => n∈thin x) = thin x := by
    ext n
    constructor
    · intro hn; exact (mem_filter.mp hn).2
    · intro hn; have hg := (mem_filter.mp (mem_filter.mp hn).1).2
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hn⟩
  have short (M : ℕ) : (Ico (M-block e x) M).filter (fun n => n∈thin x) = (Ico (M-block e x) M) ∩ thin x := by
    ext n; simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n∈thin x) hH hHx
    (boundMany e*x/(Real.log x)^(2*e+18)) (fun M _ _ => by rw [short]; exact hm M)
  rw [hI] at bound
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hfactor : ((x/block e x+1:ℕ):ℝ) ≤ (3000000*4^(e+18))*(Real.log x)^(e+18) := by
    have hnum' : ((x/block e x+1:ℕ):ℝ) ≤ 3000000*(root e x:ℝ) := by exact_mod_cast hnum
    have hc := Polylog.cutoff_le_log (e+18) (by omega : 2≤x)
    rw [mul_pow] at hc
    dsimp [root] at hnum'
    linarith only [hc, hnum']
  have hsplit : (Real.log x)^(2*e+18) = (Real.log x)^e * (Real.log x)^(e+18) := by
    rw [← pow_add]; congr 1; ring
  have key : ((thin x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+18) ≤
      (3000000*4^(e+18)*boundMany e) * x * (Real.log x)^(e+18) := by
    calc ((thin x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+18)
        = ((thin x).card:ℝ) * (Real.log x)^(2*e+18) := by rw [hsplit]; ring
      _ ≤ (((x/block e x+1:ℕ):ℝ) * (boundMany e*x/(Real.log x)^(2*e+18))) * (Real.log x)^(2*e+18) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hlog.le _)
      _ = ((x/block e x+1:ℕ):ℝ) * (boundMany e*x) := by
          have hne : (Real.log x)^(2*e+18) ≠ 0 := pow_ne_zero _ (ne_of_gt hlog)
          field_simp
      _ ≤ ((3000000*4^(e+18))*(Real.log x)^(e+18)) * (boundMany e * x) := by
          exact mul_le_mul_of_nonneg_right hfactor (by unfold boundMany; positivity)
      _ = (3000000*4^(e+18)*boundMany e) * x * (Real.log x)^(e+18) := by ring
  have hpos : (0:ℝ) < (Real.log x)^(e+18) := pow_pos hlog _
  exact le_of_mul_le_mul_right key hpos

end LongE
