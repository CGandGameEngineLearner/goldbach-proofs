import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCorrectionBase

namespace SFD.Alt
noncomputable section
open Polynomial
open Matrix Finset
variable {S : Type*} [CommRing S] {F : S} {m j : ℕ} {N M A B : Mat S}

variable [Algebra ℚ S] {R : Type*} [CommRing R]

def action (m : ℕ) (N M : Mat S) (a c : S) (b : I → S) :=
  (op m N a * op m M c) *ᵥ b

lemma op_init {a : S} (φ : S →+* R) (ha : φ a = 0) (hm : 1 ≤ m) (N : Mat S) :
    φ.mapMatrix (op m N a) = 1 := by
  rw [← map_one φ.mapMatrix,← op_zero hm N]
  ext i k
  have h := map_dvd φ (eval_dvd (x:=a) (y:=0) (windowR ℚ m 1 N 1 i k))
  rw [map_sub,map_sub,ha,map_zero,sub_zero,zero_dvd_iff,sub_eq_zero] at h
  exact h

lemma action_init {a c : S} (φ : S →+* R) (ha : φ a = 0) (hc : φ c = 0)
    (hm : 1 ≤ m) (N M : Mat S) (b : I → S) (i : I) :
    φ (action m N M a c b i) = φ (b i) := by
  have h : φ.mapMatrix (op m N a * op m M c) = 1 := by
    rw [map_mul,op_init φ ha hm,op_init φ hc hm,one_mul]
  change φ (∑ r, (op m N a * op m M c) i r * b r) = _
  rw [map_sum]
  simp only [map_mul]
  change ∑ r, φ.mapMatrix (op m N a * op m M c) i r * φ (b r) = _
  rw [h];simp [Matrix.one_apply]

lemma action_change {b : I → S} {d₁ d₂ : S} (hm : 2 ≤ m)
    (hN : ∀ i k, F ∣ N i k) (hM : ∀ i k, F ∣ M i k)
    (i : I) (hn : F^2 ∣ (N *ᵥ b) i - F*d₁) (hp : F^2 ∣ (M *ᵥ b) i - F*d₂)
    (a c u v : S) (j : ℕ) :
    F^(j+2) ∣ action m N M (a+F^j*u) (c+F^j*v) b i - action m N M a c b i -
      F^(j+1)*(u*d₁+v*d₂) := by
  have h1 : DivM F 1 N := by intro i k;rw [pow_one];exact hN _ _
  have h2 : DivM F 1 M := by intro i k;rw [pow_one];exact hM _ _
  have hq := DivM.product (op_change hm hN a u j) (op_change hm hM c v j)
    (op_one (by omega) hN a) (op_one (by omega) hM (c+F^j*v))
    (h1.smul (dvd_mul_right _ u)) (h2.smul (dvd_mul_right _ v))
  have hq' := hq.vec b i
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hq'
  have h := dvd_add (dvd_add hq'
    (show F^(j+2) ∣ F^j*u*((N *ᵥ b) i - F*d₁) by
      rw [pow_add];exact mul_dvd_mul (dvd_mul_right _ _) hn))
    (show F^(j+2) ∣ F^j*v*((M *ᵥ b) i - F*d₂) by
      rw [pow_add];exact mul_dvd_mul (dvd_mul_right _ _) hp)
  unfold action
  convert h using 1;rw [pow_succ F j];ring

omit [Algebra ℚ S] in
lemma digit_delta [IsDomain R] (φ : S →+* R) (hF : φ F ≠ 0) {d x w : S}
    (hd : IsCoprime d F) (h : F^(j+1) ∣ x-w) (he : φ x = φ w) :
    ∃ u, φ u = 0 ∧ F^(j+2) ∣ x-w-F^(j+1)*(u*d) := by
  obtain ⟨r,s,hb⟩ := hd
  obtain ⟨q,hq⟩ := h
  have h0 := congrArg φ hq
  rw [map_sub,he,sub_self,map_mul,map_pow] at h0
  have hv : φ q = 0 := (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ hF)
  refine ⟨q*r,by rw [map_mul,hv,zero_mul],q*s,?_⟩
  rw [hq,pow_succ F (j+1)]
  linear_combination -F^(j+1)*q*hb

end
end SFD.Alt
