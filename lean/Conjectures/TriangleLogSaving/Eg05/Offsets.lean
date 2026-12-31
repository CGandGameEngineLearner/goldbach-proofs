import Conjectures.TriangleLogSaving.Eg05.Level

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A L k X N : ℕ} [NeZero k] [NeZero L] {I : Segment}

def bandWidth (M W : ℕ) := width M W 3 210000
def arcCenter (W L : ℕ) [NeZero L] := centers L (W^101000)
def shifts (M W L : ℕ) := window L (bandWidth M W)
def castShift (N : ℕ) (z : ℤ) : ZMod N := z
def flatWave (I : Segment) (X : ℕ) (t : ZMod L) :=
  ∑ n ∈ I.base, wave ((X:ZMod L)*t) n

lemma flat_norm (I : Segment) (X : ℕ) (t : ZMod L) :
    ‖flatWave I X t‖ ≤ I.base.card := by
  exact (norm_sum_le _ _).trans (by simp)

lemma Level.shift_pos (r : Level M P W) : 0 < bandWidth M W :=
  r.toScale.pos_width (by decide) (by decide)


lemma Level.shift_big (r : Level M P W) : 2*M^2 < bandWidth M W := by
  apply Nat.lt_of_mul_lt_mul_right (a:=W^210000)
  rw [bandWidth,r.toScale.exact_width (by decide) (by decide)]
  convert Nat.mul_lt_mul_of_pos_right (r.toScale.cost (show 210000 < 500000 by decide))
    (pow_pos r.mpos 2) using 1 <;> ring

omit [NeZero L] in
lemma Level.shift_size (r : Level M P W) {z : ℤ} (hz : z ∈ shifts M W L) :
    z.natAbs * bandWidth M W ≤ L := (mem_window r.shift_pos _).mp hz

lemma Level.shift_cast (r : Level M P W) :
    Set.InjOn (castShift (k*L)) ↑(shifts M W L) := by
  intro z hz w hw e
  have h1 : 2*1*1^2 < bandWidth M W := by
    have hm := r.mpos
    have h := r.shift_big
    nlinarith
  have hs (z) (hz : z ∈ shifts M W L) : z.natAbs*bandWidth M W ≤ k*L :=
    (r.shift_size hz).trans (Nat.le_mul_of_pos_left _ (NeZero.pos k))
  exact offset_unique (L:=k*L) (m:=1) (u:=0) (v:=0) (by decide) h1
    (by simp) (by simp) (hs _ hz) (hs _ hw) (by simpa [castShift] using e)

lemma Level.flat_energy (r : Level M P W) (l : Room M L)
    (h : Lane I M W A) (hx : 0 < X) (hu : X ≤ M^2) :
    X * (∑ z ∈ shifts M W L, ‖flatWave I X (castShift (k*L) z)‖ ^2) ≤
      ((k*L:ℕ):ℝ) * (2*A) := by
  let D := (shifts M W L).image (castShift (k*L))
  have hl := l.larger (NeZero.pos k)
  have hs : 2*(1*X)*1^2 < bandWidth M W := by
    simpa only [one_mul,one_pow,mul_one] using (Nat.mul_le_mul_left 2 hu).trans_lt r.shift_big
  have hd : 1*X ∣ k*L := by
    rw [one_mul]
    exact hl.period _ hx (hu.trans (Nat.pow_le_pow_right r.mpos (by decide)))
  have hc : ∀ q, 0 < q → q ≤ 1 → q.Coprime X := by
    intro q hq hq'
    rw [show q = 1 by omega]
    exact Nat.coprime_one_left _
  have hD (t) (ht : t ∈ D) : Major 1 (bandWidth M W) t := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact ⟨0,by simp,z,(r.shift_size hz).trans (Nat.le_mul_of_pos_left _ (NeZero.pos k)),
      by rw [zero_add] <;> rfl⟩
  have hb (i) (hi : i ∈ I.base) (j) (hj : j ∈ I.base) :
      (1*X)*((i:ℤ)-j).natAbs < k*L := by
    rw [one_mul]
    have hv : ((i:ℤ)-j).natAbs ≤ M := by
      have := h.toProper.hi hi
      have := h.toProper.hi hj
      omega
    exact (Nat.mul_le_mul hu hv).trans_lt ((le_trans (le_of_eq (pow_succ M 2).symm)
      (Nat.pow_le_pow_right r.mpos (by decide : 3 ≤ 6))).trans_lt hl.big)
  have hp := arc_parseval D I.base (fun n => (n:ℤ)) (fun _ => (1:ℂ)) (by decide) hx hs hd
    hc hD (fun _ _ _ _ e => Int.ofNat_inj.mp e) hb
  rw [show D = _ from rfl,sum_image r.shift_cast] at hp
  simp only [one_mul,poly,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h.card) (by positivity))

lemma Level.front_eval {R : Type*} [AddCommMonoid R] (r : Level M P W)
    (f : ZMod L → R) :
    ∑ t ∈ front M W L, f t =
      ∑ u ∈ arcCenter W L, ∑ z ∈ shifts M W L, f (u+(z:ZMod L)) := by
  have hs : 2*(W^101000)^2 < bandWidth M W := by
    apply lt_of_le_of_lt _ r.shift_big
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r.toScale.budget (by decide)) _)
  rw [front,← bandWidth,arc_cover r.shift_pos,sum_image (arc_inj r.shift_pos hs),sum_product] <;> rfl

end EG05
end
