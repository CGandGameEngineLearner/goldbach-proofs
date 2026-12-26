import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Average

/-!
Iterating the correlation criterion gives density when a positive order difference is a
constant irrational phase.
-/

namespace SDR
noncomputable section
open Filter Topology Finset

open ComplexConjugate
lemma Vanish.of_eq {f g : Seq} (h : Vanish f) (e : ∀ n, f n = g n) : Vanish g := funext e ▸ h

def del {A : Type} [AddCommGroup A] (f : ℕ → A) (n : ℕ) := f (n+1)-f n
variable {A : Type} [AddCommGroup A]
lemma del_comm (k : ℕ) (f : ℕ → A) :
    del^[k+1] f = del (del^[k] f) := Function.iterate_succ_apply' _ _ _
lemma del_diff (k i j : ℕ) (f : ℕ → A) :
    del^[k] (fun n => f (n+i) - f (n+j)) = fun n => del^[k] f (n+i) - del^[k] f (n+j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [del_comm,ih,del_comm]
    funext n
    simp only [del]
    rw [show n+1+i=n+i+1 by omega,show n+1+j=n+j+1 by omega];abel
lemma del_scale (k i j : ℕ) (f : ℕ → A) :
    del^[k] (fun n => i • f n - j • f n) = fun n => i • del^[k] f n - j • del^[k] f n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [del_comm,ih,del_comm]
    funext n; simp only [del,smul_sub];abel
lemma del_const {f : ℕ → A} {x : A} (h : ∀ n, del f n = x) (n i : ℕ) :
    f (n+i) = f n + i • x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc,sub_eq_iff_eq_add.mp (h (n+i)),ih,add_smul,one_smul];abel

abbrev Tor := AddCircle (1:ℝ)
def ph (x : Tor) : ℂ := x.toCircle
lemma ph_abs (x : Tor) : ‖ph x‖ = 1 := by simp [ph]
lemma ph_diff (x y : Tor) : ph (x-y) = ph x * conj (ph y) := by
  rw [sub_eq_add_neg]
  simp only [ph,AddCircle.toCircle_add,AddCircle.toCircle_neg,Circle.coe_mul,Circle.coe_inv_eq_conj]
lemma ph_scale (i : ℕ) (x : Tor) : ph (i • x) = ph x ^ i := by simp [ph,AddCircle.toCircle_nsmul]

def Free (x : Tor) := ∀ n : ℕ, 0 < n → n • x ≠ 0
lemma Free.sub {x : Tor} (hx : Free x) {i j : ℕ} (hij : i ≠ j) : Free (i • x - j • x) := by
  intro n hn h
  rw [smul_sub,sub_eq_zero,smul_smul,smul_smul] at h
  rcases lt_or_gt_of_ne hij with h'|h'
  · have hh := Nat.mul_lt_mul_of_pos_left h' hn
    exact hx (n*j-n*i) (by omega) (by rw [sub_nsmul x hh.le,h,add_neg_cancel])
  · have hh := Nat.mul_lt_mul_of_pos_left h' hn
    exact hx (n*i-n*j) (by omega) (by rw [sub_nsmul x hh.le,h,add_neg_cancel])

lemma cancel {k : ℕ} {f : ℕ → Tor} {x : Tor} (h : ∀ n, del^[k+1] f n = x)
    (hx : Free x) : Vanish (fun n => ph (f n)) := by
  induction k generalizing f x with
  | zero =>
    have hu : UnitSeq (fun n => ph (f n)) := fun _ => ph_abs _
    have he : ph x ≠ 1 := by
      intro he
      have h0 : x = 0 := AddCircle.injective_toCircle one_ne_zero
        (by rw [AddCircle.toCircle_zero];exact Subtype.ext he)
      exact hx 1 (by decide) (by simp [h0])
    refine ((shift hu 1).mul (ph x - 1)⁻¹).of_eq ?_
    intro n
    have ht : f (n+1) = x+f n := sub_eq_iff_eq_add.mp (h n)
    rw [ht,show ph (x+f n) = ph x * ph (f n) by simp [ph,AddCircle.toCircle_add]]
    rw [← sub_one_mul,inv_mul_cancel_left₀ (sub_ne_zero.mpr he)]
  | succ k ih =>
    apply corr (fun _ => ph_abs _)
    intro i j hij
    have hh := hx.sub hij
    have he : ∀ n, del^[k+1] (fun n => f (n+i)-f (n+j)) n = i • x - j • x := by
      intro n
      simp only [del_diff]
      rw [del_comm (k+1)] at h
      rw [del_const h n i,del_const h n j];abel
    simpa only [ph_diff] using ih he hh

lemma hits {k : ℕ} {f : ℕ → Tor} {x : Tor} (h : ∀ n, del^[k+1] f n = x)
    (hx : Free x) {U : Set Tor} (hU : U ∈ 𝓝 0) : ∃ i, f i ∈ U := by
  have hc : Continuous ph := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have he := (hc.isClosedEmbedding (fun a b hab =>
    AddCircle.injective_toCircle one_ne_zero (Subtype.ext hab))).isEmbedding
  obtain ⟨V,hV,hsub⟩ := Filter.mem_comap.mp (he.toIsInducing.nhds_eq_comap (0:Tor) ▸ hU : U ∈ Filter.comap ph (𝓝 (ph 0)))
  obtain ⟨δ,hd,hball⟩ := Metric.mem_nhds_iff.mp hV
  have ho (i j : ℕ) (hij : i ≠ j) : Vanish (fun n => ph (f n)^i * conj (ph (f n)^j)) := by
    have hh : ∀ n, del^[k+1] (fun n => i • f n - j • f n) n = i • x - j • x := by
      intro n;simp only [del_scale,h]
    simpa only [ph_diff,ph_scale] using cancel hh (hx.sub hij)
  obtain ⟨i,hi⟩ := near_one (fun n => ph_abs (f n)) ho hd
  exact ⟨i,hsub (hball (by simpa [Metric.mem_ball,dist_eq_norm,show ph 0 = 1 by simp [ph]] using hi :
    ph (f i) ∈ Metric.ball (ph 0) δ))⟩

end
end SDR
