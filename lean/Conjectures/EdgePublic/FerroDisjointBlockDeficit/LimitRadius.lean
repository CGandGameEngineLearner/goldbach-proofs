import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LimitFiber

noncomputable section

namespace FTOD.EndWindow
open Finset Filter
open scoped Classical Topology

/- The rotation identity applies along any triangular array of tilted laws.
   The colour fluctuation estimate is uniform in the tilt. -/
private theorem scale_cap (s : Scale) {β p : ℝ} {k : ℕ} (hb : 0 < β)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (q : ℕ) {ε : ℝ} (he : 0 < ε)
    (a b : ℕ → ℝ) (ht : Tendsto b atTop (𝓝 0))
    (hsmall : ∀ j, (∑ σ, law (s.l j) β (a j) k σ *
      (weight 0 σ * |cnt (s.block j) k σ / s.size j - p|)) ≤ b j) :
    ∀ᶠ j in atTop, radius (s.block j) β (a j) k q ≤ (2*(q:ℝ)+1)*(p/2)^(2*q)+ε := by
  let W (j : ℕ) := law (s.l j) β (a j) k
  have hw (j : ℕ) : ∑ σ, |W j σ| * weight 0 σ ≤ 1 := by
    simp only [W, abs_of_nonneg (law_nonneg _ hb _ _ _), law_sum _ hb]
    exact le_rfl
  let c := 2*(q:ℝ)+1
  let d := ((2*q:ℕ):ℝ)
  let z := (p/2)^(2*q)
  have hηlim : Tendsto (fun η : ℝ => c*(z + d*η)) (𝓝[>] 0) (𝓝 (c*z)) := by
    have hi : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using (((hi.const_mul d).const_add z).const_mul c)
  obtain ⟨η,hη,hu⟩ := ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
    (hηlim.eventually_lt_const (lt_add_of_pos_right (c*z) he))).exists
  have hshort : Tendsto (fun j => (k:ℝ) / (4 * s.size j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (s.size_grows.const_mul_atTop (by norm_num))
  have hpoint := (((((hshort.div_const η).const_add η).const_mul d).const_add z).add
    (ht.const_mul d)).const_mul c
  have hlim := (s.pauli_rotate W hw q).add hpoint
  rw [zero_div,add_zero,mul_zero,add_zero,zero_add] at hlim
  filter_upwards [hlim.eventually_lt_const hu] with j hj
  have hs := mul_le_mul_of_nonneg_left
    (spin_coordinate_bound (s.block j) (s.pos j) hb (a j) k (2*q) hp hp' hη (hsmall j))
    (by unfold c; positivity : 0 ≤ c)
  rw [← radius_pauli]
  unfold W c z d Scale.size at *
  linarith only [hj, hs]

theorem radius_cap {β p : ℝ} {k : ℕ} (hb : 0 < β) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (q : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (R : ℕ) (d : ℝ), 0 < d ∧ ∀ r ≥ R, ∀ l ≥ r, ∀ a : ℝ,
      (∑ σ, law l β a k σ * (weight 0 σ * |cnt (boxSites r l) k σ / (V r : ℝ) - p|)) ≤ d →
      radius (boxSites r l) β a k q ≤ (2*(q:ℝ)+1)*(p/2)^(2*q)+ε := by
  by_contra! hbad
  let b (j : ℕ) := 1 / ((j:ℝ)+1)
  choose r hr l hl a hsmall hlarge using fun j : ℕ => hbad j (b j) (by unfold b; positivity)
  let s : Scale := ⟨r,l,hl,tendsto_atTop_mono hr tendsto_id⟩
  have ht : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := scale_cap s (k:=k) hb hp hp' q he a b ht (fun j => by
    rw [s.vol]
    exact hsmall j)
  obtain ⟨j,hj⟩ := hh.exists
  exact (not_le.mpr (hlarge j)) hj

theorem recover {m p : ℝ} (hm : 0 < m) (hp : 0 ≤ p)
    (h : ∀ q : ℕ, 1 ≤ q → m^(2*q) ≤ (2*(q:ℝ)+1)*(p/2)^(2*q)) :
    2*m ≤ p := by
  by_contra! hlt
  have hr : 0 ≤ (p/2)^2 / m^2 := by positivity
  have hr' : (p/2)^2 / m^2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (by linarith : p/2 < m) (by positivity) (by decide)
  have ht : Tendsto (fun q : ℕ => (2*(q:ℝ)+1) * ((p/2)^2 / m^2)^q) atTop (𝓝 0) := by
    have hl := ((tendsto_self_mul_const_pow_of_lt_one hr hr').const_mul 2).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')
    rw [mul_zero, zero_add] at hl
    exact hl.congr fun q => by ring
  obtain ⟨q,hq,hq'⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const zero_lt_one)).exists
  rw [div_pow, ← pow_mul, ← pow_mul, ← mul_div_assoc, div_lt_one (by positivity)] at hq'
  exact (not_lt.mpr (h q hq)) hq'

end FTOD.EndWindow
