import Mathlib
import Conjectures.Oeis.KimberlingDigitApproximation.Sampling
import Conjectures.Oeis.KimberlingDigitApproximation.Counts
import Conjectures.Oeis.KimberlingDigitApproximation.Approximation

/-! The counting error and bounded sampling gaps of the second column. -/
namespace RankTriples.Triple
noncomputable section
open DigitRank

variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem br_eval (i : ℕ) : rank b (b i) = i+1 := by
  have lo := (S.rb (b i) i).mp le_rfl
  have hi := S.rb (b i) (i+1)
  have : b i < b (i+1) := S.riseB i.lt_succ_self
  omega

theorem br_step (n : ℕ) :
    rank b n ≤ rank b (n+1) ∧ rank b (n+1) ≤ rank b n + 1 := by
  have h₁ := S.rb n (rank b (n+1))
  have h₂ := S.rb (n+1) (rank b (n+1))
  have h₃ := S.rb n (rank b n)
  have h₄ := S.rb (n+1) (rank b n + 1)
  have : b (rank b n) < b (rank b n + 1) := S.riseB (rank b n).lt_succ_self
  omega

theorem br_lip (m n : ℕ) (hm : m ≤ n) : rank b n + m ≤ rank b m + n := by
  induction n,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => have := S.br_step n; omega

theorem jump_bound (n : ℕ) : b (n+1) ≤ b n + 20 := by
  let j := b (n+1) - 1
  have hp := S.bmin n
  have hs : b n < b (n+1) := S.riseB n.lt_succ_self
  have h : b n ≤ j := by unfold j; omega
  have r : rank b j ≤ rank b (b n) := by
    have := S.rb j (n+1)
    rw [S.br_eval]
    unfold j at *
    omega
  have h₁ := S.divide j (by omega)
  have h₂ := S.divide (b n) (by omega)
  have h₃ := S.br_lip (b n/2) (j/2) (by omega)
  have h₄ := S.br_lip (b n/3) (j/3) (by omega)
  unfold j at *
  omega

theorem br_cover (m : ℕ) :
    rank b m ≤ m ∧ m < b (rank b m) ∧ b (rank b m) ≤ m + 20 := by
  have hh := S.rb m (rank b m)
  generalize ht : rank b m = n at *
  cases n with
  | zero => rw [S.hb] at *; omega
  | succ i =>
    have h := S.rb m i
    have := S.bmin i
    have := S.jump_bound i
    omega

theorem controlled : Control (err b) 12 := by
  refine ⟨fun n => ?_, S.err_bound⟩
  have := S.br_step n
  rw [abs_le]
  unfold err
  omega

theorem large_errors : DigitRank.Excursions (err b) := by
  obtain ⟨s,hs,h⟩ := S.frequent_excursions
  refine ⟨s,667656,hs,fun N hN => ?_⟩
  obtain ⟨i,hi,hi',hh⟩ := h N hN
  exact ⟨i,hi,hi',by linarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) i) s]⟩

theorem by_rank (u : IntSeq) {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    (hu : ∀ n, |u n - err b (n/d)| ≤ 20) :
    Tracks u (err b) (fun n => n/d) 60 := by
  have hv (i : ℕ) := abs_le.mp (hu i)
  refine ⟨by decide,?_,fun n => (hu n).trans (by decide),?_,?_⟩
  · intro n
    have h := hv n
    have h' := hv (n+1)
    have hs := S.controlled.1.span ((n+1)/d) (n/d) 1
      (by rcases hd with rfl|rfl|rfl <;> omega) (by rcases hd with rfl|rfl|rfl <;> omega)
    rw [abs_le] at hs ⊢
    omega
  · intro n j _
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm j,sub_self,abs_zero]
    positivity
  · intro m
    have hd' : 0 < d := by omega
    refine ⟨d*m,Nat.mul_le_mul_right _ (by omega),?_⟩
    have h := hu (d*m)
    rw [Nat.mul_div_cancel_left _ hd'] at h
    have hv' := abs_sub_abs_le_abs_sub (err b m) (u (d*m))
    rw [abs_sub_comm] at hv'
    omega

end
end RankTriples.Triple

namespace RankTriples
noncomputable section
open DigitRank

def column (p : ℤ) (f : ℕ → ℕ) (n : ℕ) : ℤ := p * f n - 11 * (n:ℤ)
def counted (p : ℤ) (f : ℕ → ℕ) (n : ℕ) : ℤ := p * n - 11 * (rank f n:ℤ)
def entries (f : ℕ → ℕ) : Seq := fun n => (f n:ℂ)

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem by_column (u : IntSeq) (hu : ∀ n, |u n - column 6 b n| ≤ 120) :
    Tracks u (err b) b 400 := by
  have hv (n : ℕ) := abs_le.mp (hu n)
  have near (n : ℕ) : |u n - err b (b n)| ≤ 135 := by
    have h := hv n
    unfold column at h
    rw [err,S.br_eval,abs_le]
    omega
  refine ⟨by decide,?_,fun i => (near i).trans (by decide),?_,?_⟩
  · intro n
    have h := hv n
    have h' := hv (n+1)
    unfold column at h h'
    have ht : b n < b (n+1) := S.riseB n.lt_succ_self
    have hl := S.jump_bound n
    rw [abs_le]
    omega
  · intro n d hd
    have h := hv n
    have h' := hv (n/d)
    unfold column at h h'
    have h₁ := le_abs_self (u n)
    have h₂ := neg_le_abs (u n)
    have h₃ := le_abs_self (u (n/d))
    have h₄ := neg_le_abs (u (n/d))
    rw [abs_le]
    rcases hd with rfl|rfl <;> omega
  · intro i
    obtain ⟨hn,hb,hl⟩ := S.br_cover i
    refine ⟨rank b i,by omega,?_⟩
    have h := S.controlled.1.span (b (rank b i)) i 20 hl (by omega)
    have h' := near (rank b i)
    have hb' := abs_sub_abs_le_abs_sub (err b i) (err b (b (rank b i)))
    have hu' := abs_sub_abs_le_abs_sub (err b (b (rank b i))) (u (rank b i))
    rw [abs_sub_comm] at hb' hu'
    omega

theorem offset (n : ℕ) : 2*b n ≤ a n + 40 ∧ a n < 2*b n := by
  refine ⟨?_,(S.under n).1⟩
  cases n with
  | zero => rw [S.ha,S.hb]; decide
  | succ i =>
    have : 2*b i ≤ a (i+1) := (S.first i).1.1
    have := S.jump_bound i
    omega

theorem columns (u : IntSeq) (hu : u = column 3 a ∨ u = column 6 b ∨ u = column 2 c) :
    Tracks u (err b) b 400 := by
  apply S.by_column
  intro n
  have := S.offset n
  have := S.total n
  rcases hu with rfl|rfl|rfl <;> rw [abs_le] <;> unfold column <;> omega

theorem counts_track (u : IntSeq)
    (hu : u = counted 3 a ∨ u = counted 6 b ∨ u = counted 2 c) :
    ∃ x, Tracks u (err b) x 60 := by
  rcases hu with rfl|rfl|rfl
  · refine ⟨_,S.by_rank _ (Or.inr (Or.inl rfl)) ?_⟩
    intro n
    have := S.parts n
    rw [abs_le]
    unfold counted err
    omega
  · refine ⟨_,S.by_rank _ (Or.inl rfl) ?_⟩
    intro n
    rw [Nat.div_one,abs_le]
    unfold counted err
    omega
  · refine ⟨_,S.by_rank _ (Or.inr (Or.inr rfl)) ?_⟩
    intro n
    have := S.parts n
    rw [abs_le]
    unfold counted err
    omega

end Triple
end
end RankTriples

/-! The digit-section definition, the count discrepancy and the bounded
lag between twice the middle column and the first column. -/
namespace DigitRank
noncomputable section

def kernel (k : ℕ) (u : Seq) : Set Seq :=
  {v | ∃ j r : ℕ, r < k^j ∧ v = fun n => u (k^j*n+r)}

theorem Regular.iff_rank {k : ℕ} (hk : 0 < k) (u : Seq) :
    Regular k u ↔ FiniteDimensional ℂ (Submodule.span ℂ (kernel k u)) := by
  let V := Submodule.span ℂ (kernel k u)
  constructor
  · rintro ⟨W,hW,hs,hu⟩
    apply Submodule.finiteDimensional_of_le (S₂:=W)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,r,hr,rfl⟩
    exact hs.block hk hu hr
  · intro h
    have hmem : u ∈ kernel k u := ⟨0,0,by simp,by simp⟩
    refine ⟨V,h,?_,Submodule.subset_span hmem⟩
    intro v hv d hd
    have hl : V ≤ V.comap (sectionMap k d) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,r,hr,rfl⟩
      apply Submodule.subset_span
      refine ⟨j+1,k^j*d+r,?_,?_⟩
      · rw [pow_succ]
        calc
          _ < k^j*d+k^j := Nat.add_lt_add_left hr _
          _ = k^j*(d+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hd
      · funext n
        change u (k^j*(k*n+d)+r) = _
        rw [pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    exact hl hv

variable {k D : ℕ} {g : IntSeq} {R : ℝ}

theorem Control.admits (h : Control g D) (k : ℕ) (hr : 1 < R) :
    embed g ∈ admissible k hr := by
  refine ⟨h.1.localBound, small.const (C:=(D:ℝ)) hr fun n => ?_⟩
  have he := norm_embed (fun j => g j + g (j/2) + g (j/3)) n
  have hs : |((g n + g (n/2) + g (n/3):ℤ):ℝ)| ≤ D := by exact_mod_cast h.2 _
  simpa only [residual,embed,Int.cast_add] using he.trans_le hs

theorem Control.half_admits (h : Control g D) (k : ℕ) (hr : 1 < R) :
    half (embed g) ∈ admissible k hr := by
  refine ⟨?_,small.const (C:=(D:ℝ)) hr fun n => ?_⟩
  · intro L
    obtain ⟨C,hC,hh⟩ := h.1.localBound L
    exact ⟨C,hC,fun i j hi hj => hh (i/2) (j/2) (by omega) (by omega)⟩
  · have he := norm_embed (fun j => g j + g (j/2) + g (j/3)) (n/2)
    have hs : |((g (n/2) + g (n/2/2) + g (n/2/3):ℤ):ℝ)| ≤ D := by
      exact_mod_cast h.2 _
    simpa only [residual,half,embed,Int.cast_add,Nat.div_div_eq_div_mul,Nat.mul_comm 3 2] using
      he.trans_le hs

end
end DigitRank

namespace RankTriples
noncomputable section
open DigitRank

def combine (p q r : ℂ) (a b c : ℕ → ℕ) : Seq :=
  fun i => p * a i + q * b i + r * c i

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c) {k : ℕ}
include S

theorem rank_defect :
    half (embed (err b)) - embed (counted 3 a) ∈ uniform := by
  refine ⟨(20:ℝ),fun i => ?_⟩
  have h₀ : |err b (i/2) - counted 3 a i| ≤ 20 := by
    have := S.parts i
    rw [abs_le]
    unfold counted err
    omega
  have h : |((err b (i/2) - counted 3 a i:ℤ):ℝ)| ≤ 20 := by exact_mod_cast h₀
  simpa [half,embed] using (norm_embed (fun _ => err b (i/2) - counted 3 a i) i).trans_le h

end Triple

def lag (a b : ℕ → ℕ) (n : ℕ) := 2*b n - a n

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c) {k : ℕ}
include S

theorem lag_le (n : ℕ) : lag a b n ≤ 40 := by
  unfold lag
  have := S.offset n
  omega

theorem lag_uniform : entries (lag a b) ∈ uniform := by
  refine ⟨40,fun i => ?_⟩
  simp only [entries,Complex.norm_natCast]
  exact_mod_cast S.lag_le i

theorem combine_lag (p q r : ℂ) :
    combine p q r a b c = (2*p+q+3*r) • entries b - (p+r) • entries (lag a b) := by
  ext1 i
  simp only [combine,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,entries,lag,S.total]
  rw [Nat.cast_sub (S.under i).1.le]
  push_cast
  ring

end Triple
end
end RankTriples
