import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeCurveGenerate
namespace LiuGlobalTransfer.Prime
open ICv MvPolynomial Parabolic.Hull
set_option maxHeartbeats 5000000
variable {n : ℕ} {B : Type} [Field B]
theorem Path.natural {a : Bˣ → U n B} (h : Path a) (e : B →+* B) (t : Bˣ) :
    mp e (a t) = a (Units.map e.toMonoidHom t) := by
  apply Units.ext
  ext i j
  obtain ⟨d,f,hf⟩ := h.2 (true,i,j)
  let y := Units.map e.toMonoidHom t
  have eq : e.comp (Polynomial.eval₂RingHom (Int.castRingHom B) t.val) =
      Polynomial.eval₂RingHom (Int.castRingHom B) y.val := by
    ext <;> simp [y]
  have k : e (f.eval₂ (Int.castRingHom B) t.val) = f.eval₂ (Int.castRingHom B) y.val :=
    DFunLike.congr_fun eq f
  rw [← hf,← hf,map_mul,map_pow] at k
  exact mul_left_cancel₀ (pow_ne_zero _ y.ne_zero) k

theorem stableGenerators (S : Set (Bˣ → U n B)) (all : ∀ a ∈ S, Path a)
    (e : B →+* B) (x : U n B) (hx : x ∈ generated S) : mp e x ∈ generated S := by
  change x ∈ Submonoid.closure (points S) at hx
  induction hx using Submonoid.closure_induction_left with
  | one => rw [map_one]; exact (generated S).one_mem
  | mul_left a ha b _ ih =>
    obtain ⟨u,hu,⟨t,rfl⟩,sub⟩ := pointsCurve all ha
    rw [map_mul,hu.natural]
    exact (generated S).mul_mem (sub ⟨_,rfl⟩) ih

theorem stableClosure (S : Set (Bˣ → U n B)) (all : ∀ a ∈ S, Path a)
    (e : B ≃+* B) (x : U n B) (hx : x ∈ close (generated S)) :
    mp e.toRingHom x ∈ close (generated S) := by
  have eq (y : U n B) : e.toRingHom ∘ coord y = coord (mp e.toRingHom y) := by
    funext i
    rw [Function.comp_apply]
    unfold coord
    split <;> rfl
  intro f hf
  have van : ZeroOn (generated S : Set (U n B)) (MvPolynomial.map e.symm.toRingHom f) := by
    intro y hy
    have h := hf _ (stableGenerators S all e.toRingHom y hy)
    have back : e.symm.toRingHom ∘ coord (mp e.toRingHom y) = coord y := by
      rw [← eq]
      exact funext fun i => e.symm_apply_apply _
    rw [← back,← MvPolynomial.map_eval,h,map_zero]
  have h := MvPolynomial.map_eval e.toRingHom (coord x) (MvPolynomial.map e.symm.toRingHom f)
  have id : e.toRingHom.comp e.symm.toRingHom = RingHom.id B := RingHom.ext fun _ => e.apply_symm_apply _
  rw [hx _ van,map_zero,eq,MvPolynomial.map_map,id] at h
  have fix : MvPolynomial.map (RingHom.id B) f = f := by ext; rw [coeff_map]; rfl
  rw [fix] at h
  exact h.symm
#print axioms Path.natural
#print axioms stableClosure
end LiuGlobalTransfer.Prime
