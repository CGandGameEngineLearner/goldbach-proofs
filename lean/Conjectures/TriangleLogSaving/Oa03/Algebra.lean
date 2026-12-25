import Conjectures.TriangleLogSaving.Oa03.Kernel
open Finset WOa01
namespace WOa03

def Rel (S : Finset ℕ) (d : ℕ → ℝ) (u : ℕ → ℤ) := (∑ i ∈ S, (u i : ℝ) * d i) = 0
lemma relAdd {S : Finset ℕ} {d : ℕ → ℝ} {u v : ℕ → ℤ} (hu : Rel S d u) (hv : Rel S d v) (k : ℤ) :
    Rel S d (fun i => u i + k * v i) := by
  unfold Rel at *
  simp only [Int.cast_add, Int.cast_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,hu,hv,mul_zero,add_zero]

def system3 (S : Finset ℕ) (d : ℕ → ℝ) (g : ℕ → Col) :=
  Rel S d (fun i => (g i).1) ∧ Rel S d (fun i => (g i).2.1) ∧ Rel S d (fun i => (g i).2.2)

lemma equations (a b c : ℕ) (ha : a ∈ range 2) (hb : b ∈ range 8) (hc : c ∈ range 4)
    (w v : W) (S : Finset ℕ) (hs : S ⊆ I) (hm : ∀ i ∈ I, i ∉ S → dif (cfg a b c) w v i = 0) :
    system3 S (dif (cfg a b c) w v) (col a b c) := by
  have h (u : List ℤ) (hu : annih (cfg a b c) u) : Rel S (dif (cfg a b c) w v) (vecGet u) := by
    unfold Rel; rw [sum_subset hs (fun i hi hn => by rw [hm i hi hn,mul_zero])]
    simp only [dif,mul_sub,sum_sub_distrib,hu w,hu v,sub_self]
  obtain ⟨k0,k1,k2,k3⟩ := kernel a b c ha hb hc
  have h0 := h _ k0
  have h1 := relAdd (h _ k1) h0 1
  simp only [one_mul] at h1
  have h2 := relAdd (h _ k2) h0 3
  have h3 := relAdd (h _ k3) h0 7
  exact ⟨h1,relAdd h2 h3 11,h3⟩

lemma two_alg (p q : Col) (u v : ℝ) (hu : u ≠ 0)
    (h1 : (p.1 : ℝ)*u + q.1*v = 0) (h2 : (p.2.1 : ℝ)*u + q.2.1*v = 0) : minor p q = 0 := by
  have h : (minor p q : ℝ)*u = 0 := by
    unfold minor; push_cast; linear_combination (q.2.1 : ℝ) * h1 - (q.1 : ℝ) * h2
  exact_mod_cast (mul_eq_zero.mp h).resolve_right hu

lemma three_alg (p q r : Col) (u v w : ℝ) (hu : u ≠ 0) (hw : w ≠ 0)
    (h1 : (p.1 : ℝ)*u + (q.1*v + r.1*w) = 0)
    (h2 : (p.2.1 : ℝ)*u + (q.2.1*v + r.2.1*w) = 0)
    (h3 : (p.2.2 : ℝ)*u + (q.2.2*v + r.2.2*w) = 0) (hg : good3 p q r = true) : False := by
  simp only [good3,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hg
  rcases hg with (hn | ⟨he,hn⟩) | ⟨he,hn⟩
  · have h : (vol p q r : ℝ)*u = 0 := by
      unfold vol minor; push_cast
      linear_combination ((q.2.1 : ℝ)*r.2.2 - (q.2.2 : ℝ)*r.2.1)*h1 +
        ((q.2.2 : ℝ)*r.1 - (q.1 : ℝ)*r.2.2)*h2 + ((q.1 : ℝ)*r.2.1 - (q.2.1 : ℝ)*r.1)*h3
    exact hn (by exact_mod_cast (mul_eq_zero.mp h).resolve_right hu)
  · have h : (minor p q : ℝ)*v + (minor p r : ℝ)*w = 0 := by
      unfold minor; push_cast; linear_combination (p.1 : ℝ)*h2 - (p.2.1 : ℝ)*h1
    rw [he,Int.cast_zero,zero_mul,zero_add] at h
    exact hn (by exact_mod_cast (mul_eq_zero.mp h).resolve_right hw)
  · have h : (minor p q : ℝ)*u - (minor q r : ℝ)*w = 0 := by
      unfold minor; push_cast; linear_combination (q.2.1 : ℝ)*h1 - (q.1 : ℝ)*h2
    rw [he,Int.cast_zero,zero_mul,sub_zero] at h
    exact hn (by exact_mod_cast (mul_eq_zero.mp h).resolve_right hu)

lemma pair_det {i j : ℕ} (hij : i < j) {g : ℕ → Col} {d : ℕ → ℝ} (hi : d i ≠ 0)
    (h : system3 {i,j} d g) : minor (g i) (g j) = 0 := by
  simp only [system3,Rel,sum_pair hij.ne] at h
  exact two_alg _ _ _ _ hi h.1 h.2.1
lemma not_triple {i j k : ℕ} (hij : i < j) (hjk : j < k) {g : ℕ → Col} {d : ℕ → ℝ}
    (hi : d i ≠ 0) (hk : d k ≠ 0) (h : system3 {i,j,k} d g) (hg : good3 (g i) (g j) (g k) = true) : False := by
  have hne : i ∉ ({j,k} : Finset ℕ) := by simp [hij.ne,(hij.trans hjk).ne]
  simp only [system3,Rel,sum_insert hne,sum_pair hjk.ne] at h
  exact three_alg _ _ _ _ _ _ hi hk h.1 h.2.1 h.2.2 hg
end WOa03
