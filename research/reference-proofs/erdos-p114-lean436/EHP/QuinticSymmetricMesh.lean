module

public import EHP.QuinticAreaMesh
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

theorem quintic_test_angle_add_pi (α β f g θ h : ℝ) :
    cubicPhaseTest 5 α β f g (θ+Real.pi) h = cubicPhaseTest 5 α β f g θ (-h) := by
  unfold cubicPhaseTest
  norm_num only [show (5:ℝ)-3=2 by norm_num,show (5:ℝ)-2=3 by norm_num]
  rw [show 5*(θ+Real.pi)+α=(5*θ+α)+(5:ℕ)*Real.pi by push_cast; ring,
    show 2*(θ+Real.pi)+α+β=(2*θ+α+β)+2*Real.pi by ring,
    show 3*(θ+Real.pi)+α=(3*θ+α)+(3:ℕ)*Real.pi by push_cast; ring,
    show 2*(θ+Real.pi)=2*θ+2*Real.pi by ring]
  simp only [Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_add_nat_mul_pi,Real.cos_add_nat_mul_pi]
  ring

theorem quintic_area_full_turn (α β f g : ℝ) :
    (∫⁻ θ in Icc (-Real.pi) Real.pi, ∫⁻ h : ℝ,
      if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0) =
      2*quinticPhaseArea α β f g := by
  let W (θ : ℝ) := ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
  have periodic (θ : ℝ) : W (θ+Real.pi)=W θ := by
    dsimp only [W]
    simp_rw [quintic_test_angle_add_pi]
    exact lintegral_neg_eq_self (μ:=volume)
      (fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0)
  have negHalf : (∫⁻ θ in Icc (-Real.pi) 0, W θ) = ∫⁻ θ in Icc (0:ℝ) Real.pi, W θ := by
    simpa only [neg_add_cancel,zero_add,periodic] using lintegral_Icc_translate W (-Real.pi) 0 Real.pi
  have split : (∫⁻ θ in Ioc (-Real.pi) Real.pi, W θ) =
      (∫⁻ θ in Ioc (-Real.pi) 0, W θ) + ∫⁻ θ in Ioc (0:ℝ) Real.pi, W θ := by
    rw [←Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  simp only [Measure.restrict_congr_set Ioc_ae_eq_Icc] at split
  change (∫⁻ θ in Icc (-Real.pi) Real.pi, W θ) = 2*(∫⁻ θ in Icc (0:ℝ) Real.pi, W θ)
  rw [split,negHalf,two_mul]

/-- Reflect a verified height row when the source angle is reversed.
Applying the zero count on one complete turn halves the angular loss:
the entire m by l midpoint grid costs at most 7l+3m cells. -/
theorem quintic_area_symmetric_midpoint_lower (α β f g u v : ℝ) (hu : 0<u) (hv : 0<v)
    (m l : ℕ) (span : 2*(m:ℝ)*u=Real.pi) (s : ℕ → Finset ℕ)
    (hs : ∀ j<l, s j ⊆ Finset.range m)
    (mark : ∀ j<l, ∀ i∈s j, 0<cubicPhaseTest 5 α β f g
      ((2*(i:ℝ)+1)*u) ((2*(j:ℝ)+1-(l:ℝ))*v)) :
    ENNReal.ofReal ((4*u*v)*(((∑ j ∈ Finset.range l, (s j).card)-(7*l+3*m):ℕ):ℝ)) ≤
      quinticPhaseArea α β f g := by
  classical
  let pair (j : ℕ) := s (l-1-j) ∪ (s j).image (fun i => i+m)
  have hrev {j : ℕ} (hj : j<l) : l-1-j < l := by omega
  have hpair (j : ℕ) (hj : j<l) : pair j ⊆ Finset.range (2*m) := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · have h₁ := Finset.mem_range.mp (hs _ (hrev hj) h)
      exact Finset.mem_range.mpr (by omega)
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      have h₁ := Finset.mem_range.mp (hs _ hj hk)
      exact Finset.mem_range.mpr (by omega)
  have hcount (j : ℕ) (hj : j<l) : (pair j).card=(s (l-1-j)).card+(s j).card := by
    have dj : Disjoint (s (l-1-j)) ((s j).image (fun i => i+m)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj'
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj'
      have hh := Finset.mem_range.mp (hs _ (hrev hj) hi)
      omega
    unfold pair
    rw [Finset.card_union_of_disjoint dj,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  have ht : -Real.pi+2*((2*m:ℕ):ℝ)*u=Real.pi := by push_cast; linarith only [span]
  have hmark (j : ℕ) (hj : j<l) (i : ℕ) (hi : i∈pair j) :
      0<cubicPhaseTest 5 α β f g (-Real.pi+(2*(i:ℝ)+1)*u) (-(l:ℝ)*v+(2*(j:ℝ)+1)*v) := by
    rcases Finset.mem_union.mp hi with h | h
    · have hr : ((l-1-j:ℕ):ℝ)+(j:ℝ)+1=(l:ℝ) := by exact_mod_cast (show l-1-j+j+1=l by omega)
      have e : (2*((l-1-j:ℕ):ℝ)+1-(l:ℝ))*v = -(-(l:ℝ)*v+(2*(j:ℝ)+1)*v) := by
        linarith only [congrArg (fun t : ℝ => t*v) hr]
      have flip := quintic_test_angle_add_pi α β f g (-Real.pi+(2*(i:ℝ)+1)*u)
        ((2*((l-1-j:ℕ):ℝ)+1-(l:ℝ))*v)
      rw [show -Real.pi+(2*(i:ℝ)+1)*u+Real.pi=(2*(i:ℝ)+1)*u by ring,e,neg_neg] at flip
      rw [←flip,←e]
      exact mark _ (hrev hj) _ h
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      rw [show -Real.pi+(2*((k+m:ℕ):ℝ)+1)*u=(2*(k:ℝ)+1)*u by push_cast; linarith only [span],
        show -(l:ℝ)*v+(2*(j:ℝ)+1)*v=(2*(j:ℝ)+1-(l:ℝ))*v by ring]
      exact mark _ hj _ hk
  let N := ∑ j ∈ Finset.range l, (s j).card
  have htotal : (∑ j ∈ Finset.range l, (pair j).card) = 2*N := by
    rw [Finset.sum_congr rfl (fun j hj => hcount j (Finset.mem_range.mp hj)),
      Finset.sum_add_distrib,Finset.sum_range_reflect (fun j => (s j).card)]
    exact (two_mul N).symm
  have full := quintic_rectangle_midpoint_lower α β f g (-Real.pi) (-(l:ℝ)*v) u v hu hv (2*m) l
    le_rfl ht.le pair hpair hmark
  rw [ht,quintic_area_full_turn,htotal,
    show 2*N-(14*l+3*(2*m))=2*(N-(7*l+3*m)) by omega] at full
  let S := (4*u*v)*((N-(7*l+3*m):ℕ):ℝ)
  have hi : ENNReal.ofReal (2*S) ≤ 2*quinticPhaseArea α β f g := by
    convert full using 2
    dsimp only [S]
    push_cast
    ring
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat] at hi
  have half := mul_le_mul_of_nonneg_left hi (bot_le : (0:ℝ≥0∞)≤2⁻¹)
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠⊤),one_mul,S,N] using half

end EHP
