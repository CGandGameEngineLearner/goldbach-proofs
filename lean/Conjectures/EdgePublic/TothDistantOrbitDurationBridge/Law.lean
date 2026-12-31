import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.LawClock
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.LawBridge

namespace DistantLaw

open MeasureTheory TothPTL

theorem clock_law {d : ℕ} {β : ℝ} (I : InterchangeData d β) (hb : 1 ≤ β) :
    TothFarBridge.JointLaw I.μ (clock I) := by
  intro n e a b k ha he
  let M : ℕ := Finset.univ.sup (fun i => ⌈b i⌉₊) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hbM (i : Fin n) : b i ≤ M := by
    apply Nat.le_of_ceil_le
    exact (Finset.le_sup (f := fun i => ⌈b i⌉₊) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  let E := fun p : Fin n × Fin M => side (e p.1) p.2
  let A := fun p : Fin n × Fin M => clip p.2 (a p.1)
  let B := fun p : Fin n × Fin M => clip p.2 (b p.1)
  have hA (i) : 0 ≤ A i ∧ A i ≤ B i ∧ B i ≤ β :=
    ⟨clip_nonneg _ _, clip_mono _ (ha i.1).2.le, (clip_le _ _).trans hb⟩
  have hE (p q) (hpq : p ≠ q) (h : E p = E q) : B p ≤ A q ∨ B q ≤ A p := by
    obtain ⟨h₁, h₂⟩ := side_inj h
    have hne : p.1 ≠ q.1 := fun h' => hpq (Prod.ext h' (Fin.ext h₂))
    unfold B A
    rw [h₂]
    exact (he p.1 q.1 hne h₁).imp (fun h' => clip_mono _ h') (fun h' => clip_mono _ h')
  have hcount (ω : I.Ω) (i : Fin n) :
      clock I (e i) (b i) ω - clock I (e i) (a i) ω =
        ∑ j, block I E A B ω i j := by
    rw [← clock_add I (e i) ω (ha i).2.le (hbM i), Nat.add_sub_cancel_left]
    rfl
  have hrate (i : Fin n) : (∑ j, (B (i,j) - A (i,j))) = b i - a i := by
    unfold B A
    rw [Finset.sum_sub_distrib, sum_clip ((ha i).1.trans (ha i).2.le) (hbM i),
      sum_clip (ha i).1 ((ha i).2.le.trans (hbM i))]
  simp_rw [hcount]
  rw [row_law I E A B k hM hA hE]
  simp_rw [hrate]

end DistantLaw

namespace DistantBridge

open DistantLaw

theorem rw_exists {d : ℕ} (_hd : 3 ≤ d) {β : ℝ} (hb : 1 ≤ β)
    (I : TothPTL.InterchangeData d β) : Nonempty (TothPTL.RWData d) := by
  exact ⟨{
    Ξ := I.Ω
    instM := I.instM
    ν := I.μ
    instP := I.instP
    N := clock I
    hN0_meas := fun i => clock_meas I i 0
    hN_meas := clock_meas I
    hN0 := clock_init I
    hN_mono := clock_mono I
    hN_law := clock_law I hb
  }⟩

end DistantBridge
