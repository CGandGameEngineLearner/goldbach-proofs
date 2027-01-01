import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Reduce
import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Shear
namespace Glc
variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ} {T : Finset F} {n : ℕ}
variable (v : Disc O p ord T)
include v
theorem Disc.normal {g : G F n} (hg : Intg O g.val) (hg' : Intg O (p • (g⁻¹).val)) :
    ∃ S : Finset (Fin n), ord g.val.det = S.card ∧ ∃ t : G F n, Cell p T S t ∧ K O (t⁻¹*g) := by
  obtain ⟨b,l,eq,hu,hui,hl,_⟩ := (Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa F O n).1 g
  have kl : K O l := hl
  have hb : Intg O b.val := by
    have e : b = g*l⁻¹ := by rw [eq,mul_inv_cancel_right]
    rw [e]
    exact mulI hg kl.rev.val
  have hw : Intg O (p • (b⁻¹).val) := by
    have e : b⁻¹ = l*g⁻¹ := by rw [eq,mul_inv_rev,mul_inv_cancel_left]
    rw [e,Units.val_mul,← Matrix.mul_smul]
    exact mulI kl.val hg'
  obtain ⟨S,hd,X,hx,hh⟩ := v.reduce hu hui hb hw
  obtain ⟨u,hk,_,hi,t,et,ht⟩ := v.shear (S := S) hx
  have dg : ord g.val.det = S.card := by rw [eq,v.dm,v.dk kl,add_zero,hd]
  refine ⟨S,dg,t,ht,?_⟩
  have dt : ord t.val.det = S.card := by
    have hn : (diag p S).det ≠ 0 := by
      intro hz
      have hh' := dnz t
      rw [et,Matrix.det_mul,hz,mul_zero] at hh'
      contradiction
    rw [et,Matrix.det_mul,v.mul _ _ (dnz _) hn,v.dk hk,v.dd,zero_add]
  let k := t⁻¹*b
  have e : t*k = b := mul_inv_cancel_left _ _
  have dtk : ord k.val.det = 0 := by
    have hm := v.dm t k
    rw [e,hd,dt] at hm
    omega
  have e' : (1-X)*b.val = diag p S * k.val := by
    calc
      _ = (u⁻¹).val * (t*k).val := by rw [e,hi]
      _ = _ := by
        rw [Units.val_mul,et,← mul_assoc,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  have ki : Intg O k.val := by
    intro i j
    have r := hh i j
    have hn : idx p S i ≠ 0 := by unfold idx; split <;> simp [v.nz]
    rw [e',diag,Matrix.diagonal_mul,mul_div_cancel_left₀ _ hn] at r
    exact r
  rw [eq,← mul_assoc]
  exact (v.kdet ki dtk).mul kl
end Glc

