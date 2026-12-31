import Conjectures.TriangleLogSaving.Eg05.OctMean
import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseZModBase
import Conjectures.Goldbach.Ogp02GowersLong.Bilinear

open Finset Conjectures.Goldbach.Ogp07.Peluse Conjectures.Goldbach.Ogp07.PeluseExt
open OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

structure Limited (X : ℕ) (f : ℤ → ℝ) : Prop where
  one : ∀ z, |f z| ≤ 1
  gone : ∀ z ∉ segment X, f z = 0

variable {N X H d : ℕ} {f : ℤ → ℝ}

lemma Limited.triple (hf : Limited X f) (hn : X ≤ N) : SuppTriple N 4 (cf f) := by
  refine ⟨fun z => by simpa [cf] using hf.one z, segment X, (segment_card _).trans_le hn,?_,?_⟩
  · have h : tripleSumset (segment X) ⊆ Icc (-(X:ℤ)+1) (2*X:ℤ) := by
      intro y hy
      obtain ⟨⟨⟨u,v⟩,w⟩,he,rfl⟩ := mem_image.mp hy
      simp only [mem_product,segment,mem_Icc] at he
      exact mem_Icc.mpr (by dsimp only; omega)
    apply le_trans (Nat.cast_le.mpr (card_le_card h))
    rw [Int.card_Icc]
    exact_mod_cast (show ((2*(X:ℤ)+1-(-X+1))).toNat ≤ 4*N by omega)
  · intro z hz
    simp [cf,hf.gone z hz]

lemma full_eq_zDelta (s : ℕ) (g : ZMod N → ℂ) (x : ZMod N) (h : Fin s → ZMod N) :
    full s g x h = zDelta h g x := by
  induction s generalizing g with
  | zero => exact (zDelta_zero h g x).symm
  | succ s ih =>
    rw [←Fin.cons_self_tail h,full_cons,zDelta_cons]
    exact ih _ _

variable [NeZero N]

lemma gUC_eq_cube (s : ℕ) (g : ZMod N → ℂ) : gUC N s g = cube s g := by
  simp only [gUC,cube,Fintype.expect_eq_sum_div_card,full_eq_zDelta,
    Fintype.card_fun,Fintype.card_fin,ZMod.card,←sum_div,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_natCast,Nat.cast_pow]
  rw [pow_succ]
  simp only [div_eq_inv_mul,mul_inv]
  ring

def restrict (N : ℕ) [NeZero N] (f : ℤ → ℝ) (z : ZMod N) : ℂ := cf f z.val

lemma Limited.period (hf : Limited X f) :
    periodizeIcc N 0 (X+1) (cf f) = restrict N f := by
  funext z
  simp only [periodizeIcc,restrict,zero_add]
  split_ifs with hz
  · rfl
  · rw [cf,hf.gone _ (fun he => by have := mem_Icc.mp he; omega),Complex.ofReal_zero]

lemma Limited.period_box (hf : Limited X f) (hd : 2 ≤ d)
    (hp : X+1+2*d*(2*H+1) < N) :
    normBox N H (fun _ : Fin d => 1) (cf f) ≤
      ((N:ℝ)/↑(2*H+1:ℕ))^d * ‖cube d (restrict N f)‖ := by
  have h := boxPowR_le_gU_zmod (M:=N) (s:=d) (L:=X+1) (q₀:=1) (H:=2*H+1)
    (a:=0) (f:=cf f) hd (by omega) (by omega) (by omega) (by simpa using hp)
    (fun z hz => by
      have he : z ∉ segment X := fun h0 => by
        have := mem_Icc.mp h0
        exact hz (mem_Icc.mpr (by omega))
      simp [cf,hf.gone z he])
  dsimp only at h
  rw [boxPowR_unifIcc_odd_eq_unifSymm,hf.period,gU,gUC_eq_cube] at h
  simp only [Nat.cast_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))

end EG05.Uniform
end
