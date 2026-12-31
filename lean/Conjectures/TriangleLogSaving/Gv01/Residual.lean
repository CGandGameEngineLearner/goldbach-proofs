import Conjectures.TriangleLogSaving.Gv01.Review

namespace GV01

def Fits (n r : ℕ) (f g : ℕ → ℕ) : Prop :=
  r ≡ hX16 * packOf n f + hY16 * packOf n g [MOD 16^n]

theorem Fits.cut {n r : ℕ} {f g : ℕ → ℕ} (h : Fits n r f g) {m : ℕ}
    (hm : m ≤ n) : Fits m r f g :=
  ((show r ≡ _ [MOD 16^n] from h).of_dvd (pow_dvd_pow 16 hm)).trans
    (((pack_mod hm f).mul_left _).add ((pack_mod hm g).mul_left _))

theorem Fits.low {n r : ℕ} {f g : ℕ → ℕ} (h : Fits n r f g) {m : ℕ}
    (hm : m ≤ n) (h9 : m ≤ 9) :
    r ≡ packOf m f + packOf m g [MOD 16^m] := by
  have hx : hX16 ≡ 1 [MOD 16^m] :=
    (show hX16 ≡ 1 [MOD 16^9] by rfl).of_dvd (pow_dvd_pow 16 h9)
  have hy : hY16 ≡ 1 [MOD 16^m] :=
    (show hY16 ≡ 1 [MOD 16^9] by rfl).of_dvd (pow_dvd_pow 16 h9)
  have hcore : r ≡ hX16 * packOf m f + hY16 * packOf m g [MOD 16^m] := h.cut hm
  simpa only [one_mul] using hcore.trans ((hx.mul_right _).add (hy.mul_right _))

theorem Fits.first {n r : ℕ} {f g : ℕ → ℕ} (h : Fits (n+1) r f g)
    (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1) : r % 16 = f 0 + g 0 := by
  have he := h.low (show 1 ≤ n+1 by omega) (by decide)
  have hf' := hf 0
  have hg' := hg 0
  simp only [Nat.ModEq,pow_one,packOf,Finset.sum_range_one,pow_zero,one_mul] at he
  omega

theorem Fits.test {n r : ℕ} {f g : ℕ → ℕ} (h : Fits n r f g)
    (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1) (hn : 9 ≤ n) :
    r % 68719476736 ≤ 9162596898 := by
  have he := h.low hn (le_refl 9)
  have hf' := pack_bound (n := 9) hf
  have hg' := pack_bound (n := 9) hg
  change r % 68719476736 = (packOf 9 f + packOf 9 g) % 68719476736 at he
  norm_num at hf' hg'
  omega

end GV01
