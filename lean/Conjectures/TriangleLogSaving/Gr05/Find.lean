import Conjectures.TriangleLogSaving.Gr05.Discard
import Conjectures.TriangleLogSaving.Gr05.Residues
import Conjectures.TriangleLogSaving.Gr05.Moment
import Conjectures.TriangleLogSaving.Gr05.Select

open Finset Filter Real SiftGU
open scoped Classical Topology
noncomputable section
namespace Crown

private lemma keepMass {S T : Finset ℕ} {N e w C R : ℝ} {Q : ℕ}
    (h : T ⊆ S) (hn : 0 < N) (he : 0 < e) (hw : 0 < w) (hc : 0 < C)
    (hr : R ≤ 1/e) (hs : e*N ≤ S.card*w) (hd : ((S \ T).card:ℝ)*w ≤ e/2*N)
    (hu : ∀ r : ℕ, ((S.filter fun z => z % Q = r % Q).card:ℝ)*Q*w ≤ C*N*R) :
    e/2*N ≤ T.card*w ∧ 0 < T.card ∧
    ∀ r : ℕ, ((T.filter fun z => z % Q = r % Q).card:ℝ)*Q ≤ (2*C/e^2)*T.card := by
  have eq : ((S \ T).card:ℝ) + T.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h
  have low : e/2*N ≤ T.card*w := by
    rw [← eq,add_mul] at hs
    linarith
  refine ⟨low,?_,?_⟩
  · by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',Nat.cast_zero,zero_mul] at low
    exact (not_lt_of_ge low) (by positivity)
  intro r
  apply le_of_mul_le_mul_right _ hw
  calc
    _ ≤ ((S.filter fun z => z % Q = r % Q).card:ℝ)*Q*w := by
      gcongr
    _ ≤ _ := hu r
    _ ≤ C*N*(1/e) := by gcongr
    _ = 2*C/e^2*(e/2*N) := by field_simp
    _ ≤ 2*C/e^2*(T.card*w) := by gcongr
    _ = _ := by ring

theorem find (a : ℝ) (ha : 0 < a) :
   ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ, ∀ᶠ N : ℕ in atTop, Uniform N → a * root N ≤ cash N → a * (N:ℝ) ≤ (∑ z ∈ cent N, rough N z) * root N →
   ∃ n ∈ targ N, ∃ u ∈ off N, ∃ v ∈ off N, good N u v ∧ ∃ p : ℕ, p ≤ Q ∧ p.Prime ∧ Odd p ∧ ∃ r : ZMod p, r ≠ 0 ∧
     c*N ≤ (((safeRows N n u v).filter fun (z : ℕ) => (z:ZMod p) = r).card:ℝ)*(level N)^6*root N ∧
     c*N ≤ (((safeScore N n u v).filter fun (z : ℕ) => (z:ZMod p) = r).card:ℝ)*(level N)^7 ∧
     ∃ b ∈ safeRows N n u v, (b:ZMod p) = -r := by
  obtain ⟨c,hc,hg⟩ := gain a ha
  obtain ⟨C,hC,hm⟩ := model
  obtain ⟨D,hD,ht⟩ := moment
  obtain ⟨e,he,hp⟩ := pick c C D hc hC hD
  obtain ⟨Q,hQ,hcost,δ,hδ,hr⟩ := residues (2*C/e^2) (by positivity)
  refine ⟨δ*(e/2),by positivity,Q,?_⟩
  have lim : Tendsto level atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hg,ht,hp,hm 1 one_pos (by norm_num [cost]),hm Q hQ hcost,
    discard (e/2) (by positivity),lim.eventually_gt_atTop 0,eventually_ge_atTop 1]
    with N h1 h2 h3 h4 h5 h6 hL hN
  intro hU hcash hrough
  obtain ⟨n,hn,u,hu,v,hv,g,hW,hR,hS⟩ :=
    h3 (h1 hU hcash hrough) h2 (fun n hn u hu v hv g => by
      simpa [Nat.mod_one] using h4 n hn u hu v hv g 0)
  have hx : (0:ℝ)<N := by exact_mod_cast hN
  have hy : 0 < root N := sqrt_pos.mpr hL
  obtain ⟨hd,hd'⟩ := h6 n hn u hu v hv g
  have h := h5 n hn u hu v hv g
  rw [mul_assoc] at hR hd
  obtain ⟨r1,r2,r3⟩ := keepMass
    (show safeRows N n u v ⊆ rows N n u v from filter_subset _ _) hx he (by positivity)
    hC hW hR hd (Q := Q) (fun i => by rw [← mul_assoc]; exact (h i).1)
  obtain ⟨s1,s2,s3⟩ := keepMass
    (show safeScore N n u v ⊆ score N n u v from filter_subset _ _) hx he (by positivity)
    hC hW hS hd' (Q := Q) (fun i => (h i).2)
  obtain ⟨p,hle,hpr,ho,r,hr0,hr1,hr2,hb⟩ := hr _ _ r2 s2 (fun i => ⟨r3 i,s3 i⟩)
  refine ⟨n,hn,u,hu,v,hv,g,p,hle,hpr,ho,r,hr0,?_,?_,hb⟩
  · rw [mul_assoc, mul_assoc _ ((level N)^6)]
    refine (mul_le_mul_of_nonneg_left r1 hδ.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr1 (by positivity)
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left s1 hδ.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr2 (by positivity)

end Crown
