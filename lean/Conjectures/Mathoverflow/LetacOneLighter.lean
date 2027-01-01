import Mathlib
import Conjectures.Mathoverflow.LetacOneLighter.Packing
import Conjectures.Mathoverflow.LetacOneLighter.Convolution

/-!
# One lighter label is impossible in Letac's problem

This settles the one-lighter-label case without a restriction on the other
factor. It leaves open the case of several lighter labels on both factors.
The proof below normalizes the endpoints by translation. All auxiliary facts
in this bundle are proved from Mathlib.

Mathematical sources for the argument and the related formalizations in this bundle

* Sil, MathOverflow 339137, and Ghidelli, arXiv:2209.09843, for the problem.
* Alessandro Baravelli, https://hexagonmath.org/pdf/2611.00674v3, for the
  trinomial case and the comparison at a first departure.
* twinheterodox, https://hexagonmath.org/pdf/2612.03716v1, for the
  coordinates, unit matrix, initial comparisons and arithmetic progression.
* OpenAI Codex and Cinna Davis, https://itsdavis.com/solved-conjectures/results/letac-unfair-dice/translated-supports/
  (27 December 2026), for equal runs. We use only the first grouping.
* Dev Singh and devsingh-lab, https://raw.githubusercontent.com/DevSingh05/math/main/arxiv-2209.09843/Spacing.md,
  for related comparisons involving the spacing of the units.

The further steps use a full translated matrix, a forced fractional exit,
and the transport of a full weight across the first gap. The resulting
packing contradiction works regardless of the number of runs.
-/

open Finset Polynomial Lighter Lighter.Weights

theorem Conjectures.Mathoverflow.LetacOneLighter : (by
  exact (∀ P Q : Polynomial ℝ, P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    ¬ ∃! i : ℕ, 0 < P.coeff i ∧ P.coeff i < 1)) := by
  intro P Q mp mq p q c hx
  obtain ⟨k,⟨a,b⟩,unique⟩ := hx
  obtain ⟨s,t⟩ := Weights.ends mp mq p q c
  have hk := mem_support_iff.mpr a.ne'
  have l : P.natTrailingDegree < k := (natTrailingDegree_le_of_ne_zero a.ne').lt_of_ne
    (by intro h; rw [h] at s; exact b.ne s)
  have h : k < P.natDegree := (le_natDegree_of_ne_zero a.ne').lt_of_ne
    (by intro e; rw [e,mp.coeff_natDegree] at b; exact lt_irrefl _ b)
  let V := P.support.erase k
  let u (n : ℕ) := (n:ℤ) - P.natTrailingDegree
  let j := Q.natTrailingDegree
  let y (i : ℤ) := row Q (i+j)
  have unit (n : ℕ) (hn : n ∈ V) : P.coeff n = 1 := by
    obtain ⟨ne,z⟩ := mem_erase.mp hn
    refine (cap mq p q c n).eq_or_lt.resolve_right fun d => ?_
    exact ne (unique n ⟨(p n).lt_of_ne (mem_support_iff.mp z).symm,d⟩)
  have inj : Function.Injective u := by intro m n e;unfold u at e;omega
  have product (i : ℤ) : Bit (roll (V.image u) y i + P.coeff k * y (i-u k)) := by
    have r := Weights.binary (P := P*Q) c (i+P.natTrailingDegree+j)
    rw [convolution,← add_sum_erase _ _ hk,add_comm] at r
    rw [roll,sum_image inj.injOn]
    have z (n : ℕ) : y (i-u n) = row Q (i+P.natTrailingDegree+j-n) := by
      rw [show i+P.natTrailingDegree+j-n=i-u n+j by dsimp [u];omega]
    have w : ∑ n ∈ V, y (i-u n) =
        ∑ n ∈ P.support.erase k, P.coeff n * row Q (i+P.natTrailingDegree+j-n) :=
      sum_congr rfl fun n hn => by rw [unit n hn,one_mul,z]
    rwa [w,z]
  refine Game.impossible ?_
  refine { U := V.image u
           b := y
           t := u k
           m := u P.natDegree
           B := (Q.natDegree:ℤ)-j
           a := P.coeff k
           a0 := a
           a1 := b
           t0 := by unfold u;omega
           tm := by unfold u;omega
           ut := ?_
           lo := ?_
           hi := ?_
           bounds := ?_
           zero := ?_
           past := ?_
           start := ?_
           finish := ?_
           nn := fun _ => Weights.nn q _
           binary := product }
  · rintro H
    obtain ⟨n,hn,e⟩ := mem_image.mp H
    exact (mem_erase.mp hn).1 (inj e)
  · exact mem_image.mpr ⟨P.natTrailingDegree, mem_erase.mpr
      ⟨l.ne,natTrailingDegree_mem_support_of_ne_zero mp.ne_zero⟩,by simp [u]⟩
  · exact mem_image_of_mem u (mem_erase.mpr ⟨h.ne',natDegree_mem_support_of_ne_zero mp.ne_zero⟩)
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    have pos := mem_support_iff.mp (mem_of_mem_erase hn)
    have := natTrailingDegree_le_of_ne_zero pos
    have := le_natDegree_of_ne_zero pos
    unfold u
    omega
  · intro i hi
    exact floor_zero (by dsimp [j];omega)
  · intro i hi
    exact ceiling_zero (by omega)
  · simpa [y,j,Weights.nat] using t
  · simpa [y,Weights.nat] using mq.coeff_natDegree
