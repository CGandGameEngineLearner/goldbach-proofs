import Conjectures.TriangleLogSaving.Nx05.NxLow
import Conjectures.TriangleLogSaving.Nx05.NxCert
namespace NXF
open Finset

noncomputable def tilt (a t : ℝ) (z d : ℕ → ℤ) : ℕ → ℝ :=
  fun x => a * z x + t * d x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma readTilt {i : ℕ} (hi : i ∈ I) (a t : ℝ) (z d : ℕ → ℤ) :
    lin (R i) (tilt a t z d) = a * logit z i + t * logit d i := by
  rw [linear (subR hi)]
  unfold logit tilt
  push_cast
  simp only [sum_add_distrib,← mul_sum]
  ring

def Witness (c : ℝ) (k : ℕ) : Prop := ∃ w v : ℕ → ℝ,
    ((∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧ same w v ∧
        ¬ ∀ x ∈ D, w x = v x) ∧ box c w ∧ box c v ∧ (flip w v).card = k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma tiltedWitness {m M : ℤ} {z d : ℕ → ℤ} {S : Finset ℕ}
    (cert : Fits z d m M S) (ss : S ⊆ I) (sn : S.Nonempty)
    {a t c : ℝ} (ap : 0 < a) (tp : 0 < t)
    (lo : 1 + 10000*t ≤ a*m) (up : a*M + 10000*t ≤ c) : Witness c S.card := by
  let w := tilt a t z d
  let v := tilt a (-t) z d
  have b (x) (hx : x ∈ D) : 1 ≤ w x ∧ w x ≤ c ∧ 1 ≤ v x ∧ v x ≤ c := by
    have h := cert.1 ⟨x,mem_range.mp hx⟩
    obtain ⟨l,u⟩ := abs_le.mp h.2.2
    have w1 := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ z x by exact_mod_cast h.1) ap.le
    have w2 := mul_le_mul_of_nonneg_left (show (z x:ℝ) ≤ M by exact_mod_cast h.2.1) ap.le
    have v1 := mul_le_mul_of_nonneg_left (show (-10000:ℝ) ≤ d x by exact_mod_cast l) tp.le
    have v2 := mul_le_mul_of_nonneg_left (show (d x:ℝ) ≤ 10000 by exact_mod_cast u) tp.le
    unfold w v tilt
    constructor
    · linarith only [lo,w1,v1]
    refine ⟨?_,?_,?_⟩ <;> linarith only [lo,up,w1,w2,v1,v2]
  have eq : flip w v = S := by
    ext i
    rw [flip,mem_filter]
    by_cases hi : i ∈ I
    · rw [and_iff_right hi]
      have e : logit d i ≠ 0 ↔ i ∈ S := (cert.2 ⟨i,mem_range.mp hi⟩).1
      unfold w v
      rw [readTilt hi,readTilt hi,← e]
      constructor
      · intro h z'
        simp [z'] at h
      intro nz h
      have nz' : (logit d i : ℝ) ≠ 0 := by exact_mod_cast nz
      apply mul_ne_zero tp.ne' nz'
      linarith only [h]
    exact iff_of_false (fun h => hi h.1) (fun h => hi (ss h))
  refine ⟨w,v,⟨fun x hx => zero_lt_one.trans_le (b x hx).1,
    fun x hx => zero_lt_one.trans_le (b x hx).2.2.1,?_,?_⟩,
    fun x hx => ⟨(b x hx).1,(b x hx).2.1⟩,fun x hx => (b x hx).2.2,
    congrArg Finset.card eq⟩
  · intro i hi
    have h := cert.2 ⟨i,mem_range.mp hi⟩
    unfold w v
    rw [readTilt hi,readTilt hi]
    by_cases y : i ∈ S
    · have e : logit z i = 0 := h.2 y
      rw [e];push_cast;ring
    have e : logit d i = 0 := not_ne_iff.mp (mt h.1.mp y)
    simp [e]
  · intro h
    obtain ⟨i,hi⟩ := sn
    apply (mem_filter.mp (show i ∈ flip w v from eq.symm ▸ hi)).2
    exact sum_congr rfl (fun x hx => by rw [h x hx])
end NXF
