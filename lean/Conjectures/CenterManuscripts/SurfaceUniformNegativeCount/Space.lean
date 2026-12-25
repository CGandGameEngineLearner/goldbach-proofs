import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Cong
namespace Twig
noncomputable section

open SurfaceCore Polynomial SIO
variable {G : Cfg} {W : ℕ → Prop}

lemma force_zero (h : G.Ok W) (a : ℤ) (hd : G.F^2 ∣ C a * G.α) : a = 0 := by
  let i : Fin G.n := ⟨0,h.n_pos⟩
  have hh : Cfg.toQ G.F ^ 2 ∣ C (a:ℚ) * Cfg.toQ G.α := by
    simpa [Cfg.toQ] using Polynomial.map_dvd (Int.castRingHom ℚ) hd
  have hf := Cfg.toQF_eq h i
  have hd' : G.fQ i ^ 2 ∣ C (a:ℚ) * Cfg.toQ G.α :=
    (pow_dvd_pow_of_dvd (show G.fQ i ∣ Cfg.toQ G.F from ⟨_,hf⟩) 2).trans hh
  have hc := dvd_mul_of_dvd_right ((pow_dvd_pow (G.fQ i)
    (show 2 ≤ G.k+4 by omega)).trans (h.cα i)) (C (a:ℚ))
  have he := dvd_sub hd' hc
  rw [mul_sub,sub_sub_cancel,hf, show C (a:ℚ) *
      (G.fQ i * (∏ j ∈ Finset.univ.erase i, G.fQ j) * C (G.Dc:ℚ) * G.ρ i) =
      G.fQ i * (∏ j ∈ Finset.univ.erase i, G.fQ j) * (C ((a:ℚ)*G.Dc) * G.ρ i) by rw [map_mul]; ring] at he
  have h1 := Cfg.dvd_of_fg (Cfg.fQ_ne i) (Cfg.cop_rest h i) 1 he
  rw [pow_one] at h1
  have h2 := dvd_mul_of_dvd_right (h.ρ1 i) (C ((a:ℚ)*G.Dc))
  have h3 := dvd_sub h1 h2
  rw [mul_sub,sub_sub_cancel, Cfg.fQ_eq] at h3
  have hz := (lin_dvd_f (x := 0) (y := (a:ℚ)*G.Dc)
    (c := (G.cs i : ℚ)) (r := ((G.τ i).r : ℚ)) (by rw [map_zero, zero_add]; exact h3)).2
  exact_mod_cast (mul_eq_zero.mp hz).resolve_right (show (G.Dc:ℚ) ≠ 0 by exact_mod_cast h.Dc_pos.ne')

lemma move_ring {s t : ℂ} {q q' : Qd} (hs : IsO q s) (ht : IsO q t)
    (hd : ODvd q' s t) : ODvd q s t := by
  obtain ⟨k,hk,he⟩ := hd
  by_cases h : s=0
  · rw [he,h,zero_mul]; exact ODvd.zero _
  have hc : IsO q (starRingEnd ℂ s) := by
    obtain ⟨hi,x,y,heq⟩ := hs
    refine ⟨hi.map (starRingEnd ℂ).toIntAlgHom,x-y*q.a,-y,?_⟩
    have hcon : starRingEnd ℂ q.ω = -(q.a : ℂ) - q.ω := by
      apply Complex.ext <;> simp <;> linarith [q.re_eq]
    rw [heq,map_add,map_mul,hcon]
    push_cast
    simp
    <;> ring
  obtain ⟨n,hn⟩ := hs.normSq_nat
  have hh : s * starRingEnd ℂ s = (n : ℂ) := by rw [Complex.mul_conj, hn]; simp
  have hne : (n:ℂ) ≠ 0 := by rw [← hh]; exact mul_ne_zero h (by simpa using h)
  obtain ⟨-,x,y,hxy⟩ := ht.mul hc
  refine ⟨k,⟨hk.1,x/n,y/n,?_⟩,he⟩
  rw [he,mul_comm s k,mul_assoc,hh] at hxy
  push_cast
  field_simp
  linear_combination hxy

lemma spacing (h : G.Ok W) :
    ∃ D : ℕ, ∀ {q : Qd} {T : ℂ}, IsO q T → ∀ R : ℕ, 1 ≤ R →
      (D:ℝ)*R ≤ ‖T‖ → Sep R (residue G T) := by
  obtain ⟨A,hA⟩ := exists_bnd G.α
  obtain ⟨c,hc⟩ := dvd_of_eval_dvdC (h.F_monic.pow 2) G.α.natDegree
  have ha := hA.nonneg
  refine ⟨c * (A.toNat + 1), ?_⟩
  rintro q T hT R hR hb a b ⟨q1,h1⟩ ⟨q2,h2⟩ hab
  have hva := move_ring (hT.eval_ev _) (hT.eval_ev _) h1
  have hvb := move_ring (hT.eval_ev _) (hT.eval_ev _) h2
  apply sub_eq_zero.mp
  apply force_zero h
  apply hc q _ _ (hA.C_mul (a-b)) T hT
  · have hh : (|a-b|:ℤ) * A + 1 ≤ ((A.toNat:ℤ)+1)*R := by
      rw [Int.toNat_of_nonneg ha]
      nlinarith [show (1:ℤ) ≤ R by omega]
    rw [Nat.cast_mul,mul_assoc,Nat.cast_add,Nat.cast_one] at hb
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (Nat.cast_nonneg c)).trans hb
  · rw [map_sub,sub_mul,ev_sub]
    exact hva.sub hvb

end
end Twig
