import Mathlib
import Conjectures.EdgePublic.HcClosedSubgroupLimitLift
import Conjectures.EdgePublic.HcConjugationCurveLimit
import Conjectures.EdgePublic.HcEqualFiltrationsConjugator
import Conjectures.EdgePublic.HcConjugationLimitEntryVanishing
import Conjectures.EdgePublic.HcFiltrationPreservationEntryVanishing
import Conjectures.EdgePublic.HcFiltrationInversePreservation

open Filter Conjectures.EdgePublic
namespace HCF

private theorem lift_pair {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    {G : Subgroup (Matrix (Fin n) (Fin n) F)ˣ} (hG : IsClosed (G : Set (Matrix (Fin n) (Fin n) F)ˣ))
    {f r : F → Matrix (Fin n) (Fin n) F} {x y : Matrix (Fin n) (Fin n) F}
    (hf : Tendsto f (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds x))
    (hr : Tendsto r (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds y))
    (he : ∀ s : F, s ≠ 0 → ∃ g ∈ G, g.val = f s ∧ (g⁻¹).val = r s) :
    ∃ g ∈ G, g.val = x := by
  classical
  have hex : ∀ s : F, ∃ g ∈ G, s ≠ 0 → g.val = f s ∧ (g⁻¹).val = r s := by
    intro s
    by_cases h : s = 0
    · exact ⟨1, G.one_mem, fun hs => False.elim (hs h)⟩
    obtain ⟨g,hg,heq⟩ := he s h
    exact ⟨g,hg,fun _ => heq⟩
  choose u hu hu' using hex
  have hl : Tendsto (fun s => (u s).val) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds x) := by
    apply hf.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hu' s hs).1.symm
  have hi : Tendsto (fun s => ((u s)⁻¹).val) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds y) := by
    apply hr.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hu' s hs).2.symm
  have hxy : x * y = 1 := tendsto_nhds_unique (hl.mul hi)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun s => (Units.mul_inv (u s)).symm))
  have hyx : y * x = 1 := tendsto_nhds_unique (hi.mul hl)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun s => (Units.inv_mul (u s)).symm))
  let h : (Matrix (Fin n) (Fin n) F)ˣ := ⟨x,y,hxy,hyx⟩
  exact ⟨h, HcClosedSubgroupLimitLift F n G u h hG (fun s _ => hu s) hl hi, rfl⟩

set_option maxHeartbeats 400000 in
theorem first : (by
  classical
  exact (∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 let co := fun (A : Mˣ) (w : Fin n → ℤ) (s : F) =>
   (A : M) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : M)
 let fil := fun (A : Mˣ) (w : Fin n → ℤ) (k : ℤ) =>
   Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x = fun j => (A : M) j i}
 ∀ (G : Subgroup Mˣ), IsClosed (G : Set Mˣ) →
 ∀ (A B : Mˣ) (w z : Fin n → ℤ),
 (∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co A w s) →
 (∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co B z s) →
 (∀ g ∈ G,
   (∀ k x, x ∈ fil A w k → (g : M).mulVec x ∈ fil A w k) ↔
   ∃ h ∈ G, Filter.Tendsto (fun s : F => co A w s * (g : M) * co A w s⁻¹)
     (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (h : M))) ∧
 ((∀ k, fil A w k = fil B z k) →
   ∃ h ∈ G,
     Filter.Tendsto (fun s : F => co A w s * co B z s⁻¹)
       (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (h : M)) ∧
     Filter.Tendsto (fun s : F => co A w s * (h : M) * co A w s⁻¹)
       (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1 : M)) ∧
     ∀ s : F, (h : M) * co B z s * (↑h⁻¹ : M) = co A w s))) := by
  classical
  intro F hf n M co fil G hG A B w z hA hB
  have witness (C : Mˣ) (d : Fin n → ℤ)
      (hC : ∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co C d s)
      (s : F) (hs : s ≠ 0) :
      ∃ g ∈ G, g.val = co C d s ∧ (g⁻¹).val = co C d s⁻¹ := by
    obtain ⟨g,hg,he⟩ := hC s hs
    refine ⟨g,hg,he,?_⟩
    have hd : Matrix.diagonal (fun i => s ^ d i) * Matrix.diagonal (fun i => s⁻¹ ^ d i) =
        (1 : M) := by
      rw [Matrix.diagonal_mul_diagonal]
      simp [mul_inv_cancel₀ (zpow_ne_zero _ hs), Matrix.diagonal_one]
    have he' : g.val * co C d s⁻¹ = 1 := by
      rw [he]
      dsimp only [co]
      simp only [mul_assoc]
      rw [← mul_assoc (↑C⁻¹ : M) C.val, Units.inv_mul, one_mul,
        ← mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), hd, one_mul,
        Units.mul_inv]
    exact calc
      (g⁻¹).val = (g⁻¹).val * (g.val * co C d s⁻¹) := by rw [he', mul_one]
      _ = co C d s⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  constructor
  · intro g hg
    constructor
    · intro h
      have h' := HcFiltrationInversePreservation F n A w g h
      have hfwd := HcConjugationCurveLimit F n A w g.val
        ((HcFiltrationPreservationEntryVanishing F n A w g.val).mp h)
      have hbwd := HcConjugationCurveLimit F n A w (g⁻¹).val
        ((HcFiltrationPreservationEntryVanishing F n A w (g⁻¹).val).mp h')
      obtain ⟨l,hl,el⟩ := lift_pair hG hfwd hbwd (by
        intro s hs
        obtain ⟨a,ha,ea,ia⟩ := witness A w hA s hs
        refine ⟨a * g * a⁻¹,G.mul_mem (G.mul_mem ha hg) (G.inv_mem ha),?_,?_⟩
        · simp only [Units.val_mul, ea, ia]; rfl
        · rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
          simp only [Units.val_mul, ea, ia]; rfl)
      refine ⟨l,hl,?_⟩
      rw [el]
      exact hfwd
    · rintro ⟨l,_,hl⟩
      exact (HcFiltrationPreservationEntryVanishing F n A w g.val).mpr
        (HcConjugationLimitEntryVanishing F n A w g.val l.val hl)
  · intro h
    obtain ⟨l,hl,hc,hcon⟩ := HcEqualFiltrationsConjugator F n A B w z h
    obtain ⟨k,hk,_⟩ := HcEqualFiltrationsConjugator F n B A z w (fun i => (h i).symm)
    obtain ⟨g,hg,eg⟩ := lift_pair hG hl hk (by
      intro s hs
      obtain ⟨a,ha,ea,ia⟩ := witness A w hA s hs
      obtain ⟨b,hb,eb,ib⟩ := witness B z hB s hs
      refine ⟨a * b⁻¹,G.mul_mem ha (G.inv_mem hb),?_,?_⟩
      · simp only [Units.val_mul, ea, ib]; rfl
      · rw [mul_inv_rev, inv_inv]
        simp only [Units.val_mul, eb, ia]; rfl)
    have e : g = l := Units.ext eg
    exact ⟨l,e ▸ hg,hl,hc,hcon⟩

end HCF
