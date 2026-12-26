import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Extension
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCycleOrder
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxTransportAt

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)

lemma copConst {a : ℚ} (h : a ≠ 0) (p : ℚ[X]) : IsCoprime p (C a) :=
  ⟨0,C a⁻¹,by rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ h,map_one]⟩

lemma copChange {D : Type*} [CommRing D] {p x y : D} (h : IsCoprime p y)
    (hd : p ∣ x-y) : IsCoprime p x := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨c,hc⟩ := hd
  exact ⟨a-b*c,b,by linear_combination he+b*hc⟩

lemma reducedCtr (i : Fin S.G.n) (p q : ℤ[X]) (a : ℚ[X]) (hp : p = S.G.F*q)
    (h : S.G.fQ i^(S.G.k+4) ∣ toQ p - toQ S.G.F*a) :
    S.G.fQ i ∣ toQ q - a := by
  rw [hp,toQ_mul,← mul_sub,toQF_eq S.ok i] at h
  simpa only [pow_one] using dvd_of_fg (fQ_ne _) (cop_rest S.ok i) 1
    ((pow_dvd_pow _ (by omega : 1+1 ≤ S.G.k+4)).trans h)

lemma centersQ (a b c : ℤ[X]) (ha : S.G.α = S.G.F*a) (hb : S.G.β = S.G.F*b)
    (hc : S.G.γ = S.G.F*c) (i : Fin S.G.n) :
    IsCoprime (S.G.fQ i) (toQ a) ∧ IsCoprime (S.G.fQ i) (toQ b) ∧
    IsCoprime (S.G.fQ i) (toQ c) ∧ IsCoprime (S.G.fQ i) (toQ S.L) ∧
    S.G.fQ i ∣ toQ S.L * toQ a - C (S.η:ℚ)*toQ b := by
  have h1 := S.reducedCtr i _ _ (C (S.G.Dc:ℚ)*S.G.ρ i) ha (by rw [← mul_assoc];exact S.ok.cα i)
  have h2 := S.reducedCtr i _ _ (C ((S.G.Dc:ℚ)*ratB S.G i)) hb (by
    rw [map_mul,← mul_assoc];exact S.ok.cβ i)
  have h3 := S.reducedCtr i _ _ (C (S.G.Dc:ℚ)) hc (S.ok.cγ i)
  have h4 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (S.tilt i)
  have hd : (S.G.Dc:ℚ) ≠ 0 := by exact_mod_cast S.ok.Dc_pos.ne'
  let t := S.η * ratB S.G i / rad S.G i
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero (by exact_mod_cast S.hη.ne') (S.bne i)) (r_ne S.ok i)
  refine ⟨copChange (S.copScalar i _ hd) h1,copChange (copConst (mul_ne_zero hd (S.bne i)) _) h2,
    copChange (copConst hd _) h3,copChange (S.copScalar i _ ht) h4,?_⟩
  have he : t * (S.G.Dc:ℚ) * rad S.G i = S.η * ((S.G.Dc:ℚ)*ratB S.G i) := by
    unfold t;have hr : rad S.G i ≠ 0 := r_ne S.ok i;field_simp
  have h5 := congrArg (C : ℚ →+* ℚ[X]) he
  simp only [map_mul] at h5
  convert dvd_sub (dvd_add (dvd_add (dvd_mul_of_dvd_left h4 (toQ a))
    (dvd_mul_of_dvd_right h1 (C t*S.G.ρ i))) (dvd_mul_of_dvd_right (S.r2 i) (C t*C (S.G.Dc:ℚ))))
    (dvd_mul_of_dvd_right h2 (C (S.η:ℚ))) using 1
  change _ = (toQ S.L - C t*S.G.ρ i)*_ + _ + _ - _
  rw [map_mul]
  linear_combination h5

lemma centers (D : Type*) [CommRing D] [Algebra ℚ D] :
    ∃ a b c : D[X], baseP D S.G.α = baseP D S.G.F*a ∧
      baseP D S.G.β = baseP D S.G.F*b ∧ baseP D S.G.γ = baseP D S.G.F*c ∧
      IsCoprime (baseP D S.G.F) a ∧ IsCoprime (baseP D S.G.F) b ∧ IsCoprime (baseP D S.G.F) c ∧
      IsCoprime (baseP D S.G.F) (baseP D S.L) ∧
      baseP D S.G.F ∣ baseP D S.L*a-C (S.η:D)*b := by
  obtain ⟨a,ha⟩ := S.ok.Fα
  obtain ⟨b,hb⟩ := S.ok.Fβ
  obtain ⟨c,hc⟩ := S.ok.Fγ
  refine ⟨baseP D a,baseP D b,baseP D c,by rw [ha,map_mul],by rw [hb,map_mul],by rw [hc,map_mul],?_⟩
  have ht := S.centersQ a b c ha hb hc
  have cp (p : ℤ[X]) (h : ∀ i, IsCoprime (S.G.fQ i) (toQ p)) :
      IsCoprime (baseP D S.G.F) (baseP D p) := by
    rw [S.Fprod]
    refine IsCoprime.prod_left fun i _ => ?_
    have := (h i).map (liftRat (baseP D))
    unfold fQ at this; rwa [liftZ,liftZ] at this
  refine ⟨cp _ (fun i => (ht i).1),cp _ (fun i => (ht i).2.1),
    cp _ (fun i => (ht i).2.2.1),cp _ (fun i => (ht i).2.2.2.1),?_⟩
  rw [S.Fprod]
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => S.cop D i j hij) (fun i _ => ?_)
  have := map_dvd (liftRat (baseP D)) (ht i).2.2.2.2
  unfold fQ at this
  rw [liftZ,map_sub,map_mul,map_mul,liftZ,liftZ,liftZ, lift_C,map_intCast] at this
  simpa using this

end Chart

end
end SFP
