import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Row

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)

lemma r2 (i : Fin S.G.n) : S.G.fQ i ∣ S.G.ρ i ^ 2 - C (rad S.G i) :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (S.root i)

lemma pair_mul (i : Fin S.G.n) (a b c : ℚ) (h : a * b * rad S.G i = c) (x : ℚ[X])
    (hx : S.G.fQ i ∣ x - C b * S.G.ρ i) :
    S.G.fQ i ∣ C a * S.G.ρ i * x - C c := by
  rw [← h,map_mul,map_mul]
  convert dvd_add (dvd_mul_of_dvd_right hx (C a * S.G.ρ i))
    (dvd_mul_of_dvd_right (S.r2 i) (C a * C b)) using 1;ring

lemma sq_mul (i : Fin S.G.n) (a : ℚ) (x : ℚ[X]) (hx : S.G.fQ i ∣ x - C a * S.G.ρ i) :
    S.G.fQ i ∣ x^2 - C (a^2 * rad S.G i) := by
  rw [map_mul,map_pow]
  convert dvd_add (dvd_mul_of_dvd_right hx (x+C a*S.G.ρ i))
    (dvd_mul_of_dvd_right (S.r2 i) (C a ^ 2)) using 1;ring

lemma evalSq (i : Fin S.G.n) (p : P3) (x : ℚ[X]) (hx : S.G.fQ i ∣ x - S.cX i p) :
    S.G.fQ i ∣ (1 + toQ S.L ^ 2) * x ^ 2 - C (S.fac i * value S.G i p ^ 2) := by
  let a := S.η * ratB S.G i / rad S.G i
  let b := scale S.G S.G.k * value S.G i p
  have he : S.fac i * value S.G i p ^ 2 = (1 + a^2*rad S.G i) * (b^2*rad S.G i) := by
    have hr : rad S.G i ≠ 0 := r_ne S.ok i
    unfold a b fac
    field_simp
  rw [he,map_mul,map_add,map_one]
  have hl := S.sq_mul i a _ ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (S.tilt i))
  convert dvd_add (dvd_mul_of_dvd_left hl (x^2))
    (dvd_mul_of_dvd_right (S.sq_mul i b _ hx) (1+C (a^2*rad S.G i))) using 1;ring

lemma pt_val (i : Fin S.G.n) (p : P3) :
    ((MvPolynomial.eval (adj S.η (S.τ i)).pt p : ℤ) : ℚ) = value S.G i p := by
  unfold value; rw [S.pt]; rfl

variable (P : S.Rows)
lemma test_iff (i : Fin S.G.n) (e : ℕ) (p q : P3) (x y : ℚ[X])
    (hx : S.G.fQ i ∣ x - S.cX i p) (hy : S.G.fQ i ∣ y - S.cY i q) :
    S.G.fQ i ∣ S.lhs P i e x y ↔ (adj S.η (S.τ i)).val p q e = 0 := by
  let t := adj S.η (S.τ i)
  have hr : rad S.G i ≠ 0 := r_ne S.ok i
  have ha : S.G.fQ i ∣ S.loc i 2 * x - C (t.α * value S.G i p) :=
    S.pair_mul i (t.α / (rad S.G i * scale S.G S.G.k)) (scale S.G S.G.k * value S.G i p) _
      (by have := S.scale_ne S.G.k; field_simp) x hx
  have hb : S.G.fQ i ∣ S.loc i 3 * y - C (t.β * value S.G i q) :=
    S.pair_mul i (t.β / scale S.G (S.G.k+1))
      (scale S.G (S.G.k+1) * value S.G i q / rad S.G i) _
      (by have := S.scale_ne (S.G.k+1); field_simp) y hy
  let c := (P.E:ℚ)*S.fac i
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast P.ep.ne') (S.fac_ne i)
  have hval : S.G.fQ i ∣ S.lhs P i e x y - C c * C (t.val p q e) := by
    have he := dvd_mul_of_dvd_right (dvd_add ha hb) (C c)
    have hs := dvd_mul_of_dvd_right (S.evalSq i p x hx) (C (P.E:ℚ))
    have h0 : S.loc i 0 = C t.c0 := rfl
    have h1 : S.loc i 1 = C t.c1 := rfl
    have h2 : t.sq = (S.τ i).sq := rfl
    unfold lhs sumRow Test.val
    rw [h0,h1,h2,show ((MvPolynomial.eval t.pt p:ℤ):ℚ) = _ from S.pt_val i p,
      show ((MvPolynomial.eval t.pt q:ℤ):ℚ) = _ from S.pt_val i q]
    split
    · convert dvd_add he hs using 1; simp only [c,map_mul,map_add,map_pow];ring
    · convert he using 1; simp only [c,map_add,map_mul,map_zero];ring
  rw [dvd_iff_of_dvd_sub hval,dvd_C_mul_iff hc]
  exact ⟨fQ_C i _,fun h => by change S.G.fQ i ∣ C ((adj S.η (S.τ i)).val p q e);simp [h]⟩

end Chart

end
end SFP
