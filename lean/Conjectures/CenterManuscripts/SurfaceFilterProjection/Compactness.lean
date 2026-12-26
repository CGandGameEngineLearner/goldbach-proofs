import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Transfer

namespace SFP.Frame
noncomputable section
open Filter
variable (A : Frame) (N K : A.I → ℕ)
    (hN : ∀ i, A.N i = N i)
    (high : ∀ k, ∀ᶠ i in A.U.toFilter, k ≤ K i)

include hN high in
lemma le_scale {d : A.I → ℤ} (hd : A.B (A.z d)) :
    ∀ᶠ i in A.U.toFilter, (d i).natAbs ≤ N i ^ K i := by
  obtain ⟨k,hk⟩ := hd
  have hev : ∀ᶠ i in A.U.toFilter, |d i| ≤ A.N i ^ k := Germ.coe_le.mp hk
  filter_upwards [hev,high k] with i hi hl
  have hu := hi.trans (pow_le_pow_right₀ (le_trans (by norm_num) (A.big i)) hl)
  rw [hN,← Int.natCast_natAbs] at hu
  exact_mod_cast hu

def scale (i : A.I) : ℤ := (N i ^ K i).factorial

include hN high in
lemma scale_mem : A.zz (A.scale N K) ∈ A.J := by
  intro d hd he
  induction d using Germ.inductionOn with | _ d =>
  suffices hh : A.z d ∣ A.z (A.scale N K) by
    exact hh.imp fun _ ha => congrArg A.iZ ha
  have hnz : ∀ᶠ i in A.U.toFilter, d i ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun h => he (A.zeq.mpr h)
  apply A.zdvd.mpr
  filter_upwards [hnz,A.le_scale N K hN high (d:=d) hd] with i hi hd
  rw [scale,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact Nat.dvd_factorial (Int.natAbs_pos.mpr hi) hd

include hN high in
lemma close_of_scale {t z : A.I → ℤ}
    (hm : ∀ i, t i ≡ z i [ZMOD A.scale N K i ^ 2]) :
    A.Close (A.zz t) (A.zz z) := by
  have hcong : A.z (A.scale N K)^2 ∣ A.z t - A.z z := by
    apply (A.zdvd (x:=fun i => A.scale N K i ^ 2) (y:=fun i => t i - z i)).mpr
    exact Eventually.of_forall fun i => Int.modEq_iff_dvd.mp (hm i).symm
  obtain ⟨q,hq⟩ := hcong
  intro d hd
  have hf : A.z (fun i => (((d i).natAbs^3).factorial:ℤ)) ∣ A.z (A.scale N K) := by
    apply A.zdvd.mpr
    filter_upwards [A.le_scale N K hN high (d:=fun i => d i ^ 3) (A.bpow hd 3)] with i hi
    rw [Int.natAbs_pow] at hi
    exact Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial hi)
  obtain ⟨u,hu⟩ := hf
  refine ⟨A.zz (A.scale N K) * A.iZ (u*q),
    Ideal.mul_mem_right _ _ (A.scale_mem N K hN high),?_⟩
  unfold zz
  rw [← map_sub,hq,hu,← map_mul,← map_mul]
  congr 1
  ring

end
end SFP.Frame

namespace SFD.Tilt
noncomputable section
open Filter SFP SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
variable (R : Tilt)

def Works (P : ℕ → ℤ → ℤ → Prop) (k : ℕ) :=
  ∀ N : ℕ, 2 ≤ N → ∀ t z : ℤ, (N:ℤ)^k < t →
    t ≡ z [ZMOD ((N^k).factorial:ℤ)^2] → P N t z

lemma Works.mono {P : ℕ → ℤ → ℤ → Prop} {k l : ℕ} (h : Works P k) (hkl : k ≤ l) :
    Works P l := by
  intro N hN t z ht hm
  have hh : N^k ≤ N^l := Nat.pow_le_pow_right (by omega) hkl
  exact h N hN t z (lt_of_le_of_lt (by exact_mod_cast hh) ht)
    (hm.of_dvd (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr
      (Nat.factorial_dvd_factorial hh)) _))

lemma compactTransfer (P : ℕ → ℤ → ℤ → Prop)
    (h : ∀ (A : Frame) (N : A.I → ℕ) (t z : A.I → ℤ), (∀ i, A.N i = N i) →
      ¬A.B (A.z t) → A.Close (A.zz t) (A.zz z) →
      (∀ i, ¬P (N i) (t i) (z i)) → False) :
    ∃ k : ℕ, Works P k := by
  unfold Works
  by_contra! hbad
  choose N hN t z ht hm hf using hbad
  let A : Frame := ⟨ℕ,Ultrafilter.of atTop,fun i => N i,fun i => by exact_mod_cast hN i⟩
  have high (k : ℕ) : ∀ᶠ i in A.U.toFilter, k ≤ (i:ℕ) :=
    (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)
  have huge : ¬ A.B (A.z t) := by
    intro h
    obtain ⟨i,hi⟩ := (A.le_scale N id (fun _ => rfl) high h).exists
    have hu : |t i| ≤ (N i:ℤ)^i := by
      rw [← Int.natCast_natAbs,← Nat.cast_pow]
      exact Nat.cast_le.mpr hi
    exact (ht i).not_ge ((le_abs_self _).trans hu)
  exact h A N t z (fun _ => rfl) huge (A.close_of_scale N id (fun _ => rfl) high hm) hf

end
end SFD.Tilt
