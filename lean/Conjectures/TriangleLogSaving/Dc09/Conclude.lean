import Conjectures.TriangleLogSaving.Dc09.Peak
import Conjectures.TriangleLogSaving.Dc09.Sites

-- Uses our DC06 hit definition and DC05 singular series.
noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology

private theorem smallWindow {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    ∀ᶠ K : ℕ in atTop, ∀ δ : ℝ, 0 ≤ δ → |(K:ℝ)*δ^2-w| ≤ w/2 →
      δ ≤ u/100 ∧ 10^6 ≤ u^2*δ*K := by
  let a := min (u/100) (u^2*(w/2)/10^6)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*w/a^2))]
    with K hk
  intro δ hd he
  obtain ⟨hl,hr⟩ := abs_le.mp he
  have hb : δ ≤ a := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h.le 2)
      (Nat.cast_nonneg (α := ℝ) K)
    linarith [(div_le_iff₀ (by positivity : 0 < a^2)).mp hk]
  refine ⟨hb.trans (min_le_left _ _), ?_⟩
  have hδ : 0 < δ := hd.lt_of_ne (by rintro rfl; norm_num at hl; linarith)
  apply le_of_mul_le_mul_right _ hδ
  have h1 := (le_div_iff₀ (by norm_num : (0:ℝ) < 10^6)).mp (hb.trans (min_le_right _ _))
  have h2 := mul_le_mul_of_nonneg_left (show w/2 ≤ (K:ℝ)*δ^2 by linarith) (sq_nonneg u)
  linarith

private theorem normalize (K N t : ℕ) (hk : 4 ≤ K) (X : ℝ) :
    (t:ℝ)*K^2*(log ((8^K:ℕ):ℝ))^2/(sg N*X) = val K N t X/(3*H) := by
  have he : log ((8^K:ℕ):ℝ) = (K:ℝ)*(3*H) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num [H]
  have hK : (0:ℝ) < K := by positivity
  have hH : 0 < H := log_pos (by norm_num)
  unfold val normC lengthL
  rw [he]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

private theorem scaled {w u ε : ℝ} {K N : ℕ} (h : Estimate)
    (hk : 4 ≤ K) (hu : u ≤ ε/500) (he : 0 < ε) (hr : rich K N u)
    (hδ : |(K:ℝ)*(log ((N:ℝ)/((8^K:ℕ):ℝ))/6)^2-w| ≤ ε/10) :
    |(peak K N:ℝ)*K^2*(log ((8^K:ℕ):ℝ))^2/(sg N*((N/2:ℕ):ℝ)) - opt w/(3*H)| ≤ ε := by
  have hh : 1/2 ≤ H := by
    have h1 := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h1
    unfold H
    linarith
  have h1 := h hr rfl
  rw [normalize K N _ hk, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < 3*H),
    div_le_iff₀ (by linarith : 0 < 3*H)]
  have h2 := mul_le_mul_of_nonneg_left hh he.le
  obtain ⟨hl,hu'⟩ := abs_le.mp hδ
  unfold opt at h1 ⊢
  obtain ⟨ha,hb⟩ := abs_le.mp h1
  simp only [min_def] at ha hb ⊢
  split_ifs at ha hb ⊢ <;> rw [abs_le] <;> constructor <;> linarith

theorem conclude (h : Estimate) : (open scoped Classical in
let Sg := fun N : ℕ => 2 * ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ N then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
∀ w : ℝ, 0 < w → ∃ z : ℝ, 0 < z ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
∀ H : ℕ, 1 ≤ H → ∃ k₀ : ℕ, ∀ K : ℕ, k₀ ≤ K → 4 ≤ K →
let Y : ℕ := 8^K
let L := Real.log Y
let δ := fun N : ℕ => Real.log ((N:ℝ)/Y)/6
let J := (Finset.Ico Y (2*Y)).filter fun (N : ℕ) => Even N ∧ (Y:ℝ)*(1+1/L^2) ≤ (N:ℝ) ∧ |(K:ℝ)*(δ N)^2-w| ≤ η
let good := fun N : ℕ =>
 let X := N/2
 let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
 let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
 let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
 let D := (2^(K-1)*X-1).sqrt + 1
 let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
 let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
  (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
 let hit := fun t : ℕ => ∃ S T : Finset ℕ, S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
  same S T ∧ 0 < t ∧ G S = t ∧ G T = 0 ∧ S.card = (K+1)*t ∧ T.card = S.card
 let tmax := (Finset.range (N+1)).sup (fun t => if hit t then t else 0)
 let Z := (tmax:ℝ)*(K:ℝ)^2*L^2/(Sg N*X)
 |Z-z| ≤ ε
((@Finset.filter ℕ (fun N => ¬good N) (fun _ => Classical.propDecidable _) J).card:ℝ) ≤ Y/L^H) := by
  intro Sg w hw
  have hh : 0 < H := log_pos (by norm_num)
  refine ⟨opt w/(3*H), by unfold opt; positivity, ?_⟩
  intro ε he
  let u := min (1/100000) (ε/500)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨min (w/2) (ε/10), by positivity, ?_⟩
  intro A ha
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1
    ((sites u hu (min_le_left _ _) A ha).and (smallWindow hw hu))
  refine ⟨k₀, ?_⟩
  intro K hk h4 Y L δ J good
  obtain ⟨hs,hw'⟩ := hk₀ K hk
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hs
  intro N hn
  simp only [mem_filter] at hn
  obtain ⟨hn',hbad⟩ := hn
  obtain ⟨hnY, hnE, hnL, hnW⟩ := mem_filter.mp hn'
  have hy : (0:ℝ) < Y := by unfold Y; positivity
  have hny : (Y:ℝ) ≤ N := by exact_mod_cast (mem_Ico.mp hnY).1
  have hd : 0 ≤ δ N := div_nonneg (log_nonneg ((one_le_div hy).mpr hny)) (by norm_num)
  have hpair := hw' (δ N) hd (hnW.trans (min_le_left _ _))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hnY,hnE,hnL,hpair⟩, ?_⟩
  intro hr
  exact hbad (scaled h h4 (min_le_right _ _) he hr (hnW.trans (min_le_right _ _)))

end Dike
