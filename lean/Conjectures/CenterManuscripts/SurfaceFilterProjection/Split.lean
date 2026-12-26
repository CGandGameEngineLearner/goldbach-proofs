import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Shear

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)

lemma cancelF (i : Fin S.G.n) (n k : ℕ) (p : ℚ[X]) :
    S.G.fQ i ^ (n+k) ∣ toQ S.G.F ^ n * p ↔ S.G.fQ i ^ k ∣ p := by
  rw [toQF_eq S.ok i,mul_pow,pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ (fQ_ne _))]
  exact ⟨fun h => (cop_rest S.ok i).pow.dvd_of_dvd_mul_left h,fun h => dvd_mul_of_dvd_right h _⟩

lemma cancelF1 (i : Fin S.G.n) (p : ℚ[X]) :
    S.G.fQ i ^ 2 ∣ toQ S.G.F * p ↔ S.G.fQ i ∣ p := by
  simpa using S.cancelF i 1 1 p

lemma fF (i : Fin S.G.n) : S.G.fQ i ∣ toQ S.G.F :=
  by rw [toQF_eq S.ok i];exact dvd_mul_right _ _
lemma root (i : Fin S.G.n) : S.G.fQ i^2 ∣ S.G.ρ i ^ 2 - C (rad S.G i) :=
  (pow_dvd_pow _ (by omega)).trans (S.ok.ρ2 i)

lemma readPair (w : List (Fin 3)) (i : Fin S.G.n) (p p' q q' : P3)
    (h : Entries S.G.d w p p' q q') (x v : ℚ[X])
    (hu : toQ (S.G.nu w 0) = toQ S.G.F ^ S.G.k * x)
    (hv : toQ (S.G.nu w 1) = toQ S.G.F ^ S.G.k * v) :
    S.G.fQ i^2 ∣ x - (C (scale S.G S.G.k * value S.G i p) * S.G.ρ i +
       toQ S.G.F * C (scale S.G (S.G.k+1) * ratB S.G i * value S.G i q')) ∧
    S.G.fQ i^2 ∣ v - (C (scale S.G S.G.k * ratB S.G i * value S.G i p') +
       toQ S.G.F * (C (scale S.G (S.G.k+1) * value S.G i q) * S.G.ρ i)) := by
  have h1 := jet S.ok w i S.G.k le_rfl 0 _ _ _ _ h.1 h.2.2.2 ⟨_,hu⟩
  have h2 := jet S.ok w i S.G.k le_rfl 1 _ _ _ _ h.2.1 h.2.2.1 ⟨_,hv⟩
  rw [hu] at h1
  rw [hv] at h2
  simp only [point, evQ, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at h1 h2
  constructor
  · apply (S.cancelF i S.G.k 2 _).mp
    convert h1 using 1; simp only [scale,ratB,map_mul]; ring
  · apply (S.cancelF i S.G.k 2 _).mp
    convert h2 using 1; simp only [scale,ratB,map_mul]; ring

def cX (i : Fin S.G.n) (p : P3) := C (scale S.G S.G.k * value S.G i p) * S.G.ρ i
def cY (i : Fin S.G.n) (q : P3) :=
  C (scale S.G (S.G.k+1) * value S.G i q / rad S.G i) * S.G.ρ i
def diff (i : Fin S.G.n) (p p' : P3) := scale S.G S.G.k * ratB S.G i *
    (value S.G i p' - S.η * value S.G i p)

lemma valSharp (i : Fin S.G.n) (q q' : P3) :
    value S.G i (sharp S.η q q') = rad S.G i * value S.G i q -
      S.η * ratB S.G i ^ 2 * value S.G i q' := by
  simp [value,sharp, Test.pt,rad,ratB];ring

lemma readShear (w : List (Fin 3)) (i : Fin S.G.n) (p p' q q' : P3)
    (h : Entries S.G.d w p p' q q') (x v : ℚ[X])
    (hu : toQ (S.G.nu w 0) = toQ S.G.F ^ S.G.k * x)
    (hv : toQ (S.G.nu w 1) = toQ S.G.F ^ S.G.k * v) :
    S.G.fQ i ∣ x - S.cX i p ∧
    S.G.fQ i^2 ∣ (v - toQ S.L * x) - (C (S.diff i p p') + toQ S.G.F * S.cY i (sharp S.η q q')) := by
  obtain ⟨hx,hv⟩ := S.readPair w i p p' q q' h x v hu hv
  constructor
  · have ha := dvd_add ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hx)
      (dvd_mul_of_dvd_left (S.fF i) (C (scale S.G (S.G.k+1) * ratB S.G i * value S.G i q')))
    convert ha using 1; unfold cX;ring
  let d := S.η * ratB S.G i / rad S.G i
  have hd : (d * rad S.G i) = S.η * ratB S.G i := div_mul_cancel₀ _ (r_ne S.ok i)
  have hy : scale S.G (S.G.k+1) * value S.G i (sharp S.η q q') / rad S.G i =
      scale S.G (S.G.k+1) * value S.G i q - d * (scale S.G (S.G.k+1) * ratB S.G i * value S.G i q') := by
    rw [S.valSharp]; unfold d; have hn : rad S.G i ≠ 0 := r_ne S.ok i
    field_simp
  have ha := dvd_sub (dvd_sub (dvd_sub hv (dvd_mul_of_dvd_left (S.tilt i) x))
    (dvd_mul_of_dvd_right hx (C d * S.G.ρ i))) (dvd_mul_of_dvd_right (S.root i)
      (C d * C (scale S.G S.G.k * value S.G i p)))
  unfold cY
  rw [hy]
  have he : S.diff i p p' = scale S.G S.G.k * ratB S.G i * value S.G i p' -
      d * (scale S.G S.G.k * value S.G i p) * rad S.G i := by
    unfold diff; linear_combination scale S.G S.G.k * value S.G i p * hd
  rw [he]
  convert ha using 1; simp only [d,map_mul,map_sub]; ring

end Chart

end
end SFP
