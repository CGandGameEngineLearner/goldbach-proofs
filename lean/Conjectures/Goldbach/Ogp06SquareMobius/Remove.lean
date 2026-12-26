import Conjectures.Goldbach.Ogp06SquareMobius.Lower

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Remove.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-!
SPDX-License-Identifier: Apache-2.0
Removing multiples of a prime by the Hecke relation. The reindexing step
adapts Goldbach-Proofs contributors' Anon01Hecke.dil_series.
-/
noncomputable section
open Filter Function
namespace OGP

def drop (p : ℕ) (a : ℕ → ℂ) (n : ℕ) := if p ∣ n then 0 else a n
def stretch (r : ℕ) (a : ℕ → ℂ) (n : ℕ) := if r ∣ n then a (n/r) else 0

lemma stretch_series {a : ℕ → ℂ} {N k : ℕ} (f : Wave N k a) {r : ℕ} (hr : 0 < r)
    (z : ℂ) (hz : 0 < z.im) :
    HasSum (term (stretch r a) z) (series a (r*z)) := by
  have hi : Injective (fun n : ℕ => r*n) := fun _ _ eq => Nat.eq_of_mul_eq_mul_left hr eq
  apply (hi.hasSum_iff ?_).mp
  · have hp : 0 < ((r:ℂ)*z).im := by simp [hz, hr]
    convert (f.summ _ hp).hasSum using 1
    case e'_6 => rfl
    funext n
    simp only [comp_apply, term, stretch, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hr,
      Nat.cast_mul]
    congr 2
    ring
  · intro n hn
    have h : ¬r ∣ n := fun ⟨j,hj⟩ => hn ⟨j,hj.symm⟩
    simp [term, stretch, h]

variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

namespace Form

lemma drop_eq (f : Form N k χ a) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    drop p a n = a n - a p * stretch p a n + χ p * (p:ℂ)^(k-1) * stretch (p*p) a n := by
  by_cases h : p ∣ n
  · obtain ⟨m,rfl⟩ := h
    simp only [drop, stretch, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos,
      Nat.mul_dvd_mul_iff_left hp.pos, ← Nat.div_div_eq_div_mul]
    rcases m.eq_zero_or_pos with rfl|hm
    · simp [f.zero]
    rw [f.at_prime hp hm]
    split <;> ring
  · have hh : ¬p*p ∣ n := fun e => h (dvd_trans (dvd_mul_right _ _) e)
    simp [drop,stretch,h,hh]

def D (k p : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  series a z - a p * series a (p*z) + χ p * (p:ℂ)^(k-1) * series a (↑(p*p : ℕ)*z)

lemma drop_hasSum (f : Form N k χ a) {p : ℕ} (hp : p.Prime) (z : ℂ) (hz : 0 < z.im) :
    HasSum (term (drop p a) z) (D k p χ a z) := by
  have h := ((f.summ z hz).hasSum.sub ((stretch_series f.wave hp.pos z hz).mul_left (a p))).add
    ((stretch_series f.wave (Nat.mul_pos hp.pos hp.pos) z hz).mul_left (χ p * (p:ℂ)^(k-1)))
  convert h using 1
  case e'_6 => rfl
  funext n
  rw [term, f.drop_eq hp]
  unfold term
  ring

lemma drop_series (f : Form N k χ a) {p : ℕ} (hp : p.Prime) (z : ℂ) (hz : 0 < z.im) :
    series (drop p a) z = D k p χ a z := (f.drop_hasSum hp z hz).tsum_eq

lemma scale_modular (f : Form N k χ a) {r : ℕ} (hr : 0 < r)
    {u v w d : ℤ} (he : u*d-v*w = 1) (hw : (N:ℤ)*r ∣ w) (z : ℂ) (hz : 0 < z.im) :
    series a (r*((u*z+v)/(w*z+d))) =
      χ (d : ZMod N) * (w*z+d)^k * series a (r*z) := by
  obtain ⟨s,rfl⟩ := hw
  have h1 : u*d-(r*v)*(N*s) = 1 := by linear_combination he
  have h2 : 0 < ((r:ℂ)*z).im := by simp [hz,hr]
  have h := f.modular _ _ _ _ h1 (dvd_mul_right _ _) _ h2
  push_cast at h ⊢
  rw [mul_div_assoc', show (r:ℂ) * (u*z+v) = u * (r*z) + r*v by ring,
    show (N:ℂ)*r*s*z + d = N*s*(r*z) + d by ring]
  exact h

lemma scale_bound (_f : Form N k χ a) {C : ℝ}
    (hb : ∀ z : ℂ, 0 < z.im → ‖series a z‖ * z.im ^ ((k:ℝ)/2) ≤ C)
    {r : ℕ} (hr : 0 < r) (z : ℂ) (hz : 0 < z.im) :
    ‖series a (r*z)‖ * z.im ^ ((k:ℝ)/2) ≤ C := by
  have hi : ((r:ℂ)*z).im = (r:ℝ)*z.im := by simp
  have h1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h2 : 0 < ((r:ℂ)*z).im := by rw [hi]; positivity
  refine le_trans ?_ (hb _ h2)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.le ?_ (by positivity)) (norm_nonneg _)
  rw [hi]
  exact le_mul_of_one_le_left hz.le h1

lemma drop_bound (f : Form N k χ a) {p : ℕ} (hp : p.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im →
      ‖series (drop p a) z‖ * z.im^((k:ℝ)/2) ≤ C := by
  obtain ⟨C,hC,h⟩ := f.bound
  let c := χ p * (p:ℂ)^(k-1)
  refine ⟨C+‖a p‖*C+‖c‖*C, by positivity, fun z hz => ?_⟩
  rw [f.drop_series hp z hz, D]
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) (by positivity)).trans ?_
  rw [add_mul, add_mul, norm_mul, norm_mul c, mul_assoc, mul_assoc]
  exact add_le_add (add_le_add (h _ hz)
    (mul_le_mul_of_nonneg_left (f.scale_bound h hp.pos z hz) (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left (f.scale_bound h (Nat.mul_pos hp.pos hp.pos) z hz) (norm_nonneg _))

theorem drop_wave (f : Form N k χ a) {p : ℕ} (hp : p.Prime) :
    Wave (N * (p*p)) k (drop p a) := by
  refine ⟨Nat.mul_pos f.level (Nat.mul_pos hp.pos hp.pos), f.weight, by simp [drop],
    by simp [drop,hp.not_dvd_one,f.one], fun z hz => (f.drop_hasSum hp z hz).summable, f.drop_bound hp, ?_⟩
  intro u v w d he hw z hz
  rw [Nat.cast_mul] at hw
  have hN : (N:ℤ) ∣ w := dvd_trans (dvd_mul_right _ _) hw
  have hw1 : (N:ℤ)*p ∣ w := by
    rw [Nat.cast_mul, ← mul_assoc] at hw
    exact dvd_trans (dvd_mul_right _ _) hw
  let z' := ((u:ℂ)*z+v)/(w*z+d)
  have hn : (w:ℂ)*z+d ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at hi
    have hw' : w = 0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right hz.ne'
    have hd' : d = 0 := by simpa [hw'] using h
    simp [hw',hd'] at he
  have hz' : 0 < z'.im := by
    rw [show z'.im = _ from im_transform he z]
    exact div_pos hz (pow_pos (norm_pos_iff.mpr hn) _)
  have hh : series (drop p a) z' = χ (d : ZMod N) * ((w*z+d)^k * series (drop p a) z) := by
    rw [f.drop_series hp _ hz',f.drop_series hp _ hz,D,D]
    unfold z'
    rw [f.modular u v w d he hN z hz, f.scale_modular hp.pos he hw1 z hz,
      f.scale_modular (Nat.mul_pos hp.pos hp.pos) he hw z hz]
    ring
  rw [hh,norm_mul,char_unit _ he hN,one_mul]

end Form
end OGP
