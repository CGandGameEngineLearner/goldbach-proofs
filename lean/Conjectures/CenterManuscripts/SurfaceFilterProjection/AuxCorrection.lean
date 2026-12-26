import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCorrectionStep

namespace SFD.Alt
noncomputable section
open Polynomial
open Matrix Finset
variable {S : Type*} [CommRing S] {F : S} {m j : ℕ} {N M A B : Mat S}

structure Diagonal (F : S) (N M : Mat S) (b : I → S) (d₁ d₂ : S) : Prop where
  hN : ∀ i k, F ∣ N i k
  hM : ∀ i k, F ∣ M i k
  cop₁ : IsCoprime d₁ F
  cop₂ : IsCoprime d₂ F
  nn : F^2 ∣ (N *ᵥ b) 0 - F*d₁
  nm : F^2 ∣ (N *ᵥ b) 1
  mn : F^2 ∣ (M *ᵥ b) 0
  mm : F^2 ∣ (M *ᵥ b) 1 - F*d₂

variable [Algebra ℚ S] {R : Type*} [CommRing R] [IsDomain R] {b : I → S} {d₁ d₂ x y : S}

lemma Diagonal.refine_all (h : Diagonal F N M b d₁ d₂) (hm : 2 ≤ m) (φ : S →+* R)
    (hF : φ F ≠ 0) (hx : F ∣ x-b 0) (hy : F ∣ y-b 1) (ex : φ x = φ (b 0)) (ey : φ y = φ (b 1))
    (j : ℕ) :
    ∃ a c, φ a = 0 ∧ φ c = 0 ∧
      F^(j+1) ∣ x-action m N M a c b 0 ∧ F^(j+1) ∣ y-action m N M a c b 1 := by
  have hm' : 1 ≤ m := by omega
  induction j with
  | zero =>
    refine ⟨0,0,map_zero _,map_zero _,?_⟩
    simpa [action,op_zero hm'] using And.intro hx hy
  | succ j ih =>
    obtain ⟨a,c,ha,hc,hx',hy'⟩ := ih
    obtain ⟨u,hu,hdu⟩ := digit_delta φ hF h.cop₁ hx' (ex.trans (action_init φ ha hc hm' N M b 0).symm)
    obtain ⟨v,hv,hdv⟩ := digit_delta φ hF h.cop₂ hy' (ey.trans (action_init φ ha hc hm' N M b 1).symm)
    have h1 := action_change (d₂:=0) hm h.hN h.hM 0 h.nn (by simpa using h.mn) a c u v j
    have h2 := action_change (d₁:=0) hm h.hN h.hM 1 (by simpa using h.nm) h.mm a c u v j
    refine ⟨a+F^j*u,c+F^j*v,by simp [ha,hu],by simp [hc,hv],?_,?_⟩
    · convert dvd_sub hdu h1 using 1;ring
    convert dvd_sub hdv h2 using 1;ring

theorem Diagonal.correct (h : Diagonal F N M b d₁ d₂) (φ : S →+* R)
    (hF : φ F ≠ 0) (hx : F ∣ x-b 0) (hy : F ∣ y-b 1) (ex : φ x = φ (b 0)) (ey : φ y = φ (b 1))
    (m : ℕ) :
    ∃ a c, φ a = 0 ∧ φ c = 0 ∧
      F^m ∣ x-action m N M a c b 0 ∧ F^m ∣ y-action m N M a c b 1 := by
  by_cases hm : 2 ≤ m
  · obtain ⟨j,rfl⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
    exact h.refine_all hm φ hF hx hy ex ey j
  refine ⟨0,0,map_zero _,map_zero _,?_⟩
  rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
  · simp
  simpa [action,op_zero (m:=1) le_rfl] using And.intro hx hy

theorem correct_at [Algebra ℚ R] {F : R[X]} {N M : Mat R[X]} {b : I → R[X]} {d₁ d₂ x y : R[X]}
    (h : Diagonal F N M b d₁ d₂) (t : R) (hF : F.eval t ≠ 0)
    (hx : F ∣ x-b 0) (hy : F ∣ y-b 1) (ex : x.eval t = (b 0).eval t) (ey : y.eval t = (b 1).eval t)
    (m : ℕ) :
    ∃ a c : R[X], a.eval t = 0 ∧ c.eval t = 0 ∧
      F^m ∣ x-action m N M a c b 0 ∧ F^m ∣ y-action m N M a c b 1 :=
  h.correct (evalRingHom t) hF hx hy ex ey m

end
end SFD.Alt
