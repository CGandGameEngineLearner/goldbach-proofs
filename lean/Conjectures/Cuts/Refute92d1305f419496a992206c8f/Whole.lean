import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Gram
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Support
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.PerturbBase
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Sieve

-- Uses the Gc07 estimates of tiphereth-a and kamyururi through Sieve.
open Finset Filter Real
open scoped Classical
noncomputable section
namespace AsymG

private theorem flipEng {n : ℕ} {X : Finset ℕ} (hx : fits n X) :
    eng n (flip n X) (flip n X) = eng n X X := by
  have inj : Set.InjOn (fun x : ℕ => n-x) X := by
    intro x hx' y hy' h
    have := hx x hx'
    have := hx y hy'
    dsimp at h
    omega
  unfold eng cost
  refine sum_congr rfl fun d _ => ?_
  rw [cross_sum, cross_sum, flip, sum_image inj]
  conv_rhs => rw [sum_comm]
  congr 1
  refine sum_congr rfl fun x hx' => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun y hy' => ?_
  have := hx x hx'
  have := hx y hy'
  simp only [show ((n-y:ℕ):ℤ)-(n-x:ℕ) = (x:ℤ)-y by omega]

private theorem addEng (n D : ℕ) (X : Finset ℕ) :
    eng n (X.image (· + D)) (X.image (· + D)) = eng n X X := by
  have inj : Set.InjOn (fun x : ℕ => x+D) X :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  unfold eng cost
  refine sum_congr rfl fun d _ => ?_
  rw [cross_sum, cross_sum, sum_image inj]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun y _ => ?_
  simp only [show ((y+D:ℕ):ℤ)-(x+D:ℕ) = (y:ℤ)-x by omega]

private theorem flipFits (n : ℕ) (X : Finset ℕ) : fits n (flip n X) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact Nat.sub_le _ _

private theorem bFits (n : ℕ) : fits n (B n) := by
  intro x hx
  exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2

private theorem noiseFits {n D : ℕ} {C : Finset ℕ} (hc : ready n C) :
    fits n (noise n D C) := by
  intro x hx
  simp only [noise, mem_union] at hx
  rcases hx with (hx|hx)|(hx|hx)
  · exact (mem_Icc.mp (mem_filter.mp (hc.1.1.1 (Finset.mem_sdiff.mp hx).1)).1).2
  · exact bFits n x (Finset.mem_sdiff.mp hx).1
  · exact flipFits n _ x hx
  · exact flipFits n _ x hx

private theorem noiseEng {n : ℕ} (g : Room n) {X : Finset ℕ} (hs : (X.card:ℝ) ≤ z n 29) :
    eng n X X ≤ vol n 87 := by
  unfold eng cost
  calc
    _ ≤ ∑ d ∈ W n, cross X X d * z n 29 := by
      refine sum_le_sum fun d _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left ((le_left X X d).trans hs) (cross_nn _ _ _)
    _ ≤ z n 29 * z n 29 * z n 29 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((le_total X X _).trans
        (mul_le_mul hs hs (Nat.cast_nonneg _) (g.zp 29).le)) (g.zp 29).le
    _ = _ := g.three 29 29 29

private theorem moveEng {n D : ℕ} (g : Room n) {X : Finset ℕ}
    (hs : (X.card:ℝ) ≤ z n 23)
    (hb : ∀ d ∈ W n, d ≠ 0 → d ≠ D → d ≠ -(D:ℤ) → cross X X d ≤ z n 47) :
    eng n X X ≤ vol n 90 := by
  let E : Finset ℤ := {0,(D:ℤ),-(D:ℤ)}
  have hx : (X.card:ℝ) ≤ n := hs.trans ((g.zm (Nat.zero_le _)).trans_eq g.z0)
  have he : E.card ≤ 3 := by
    unfold E
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
  have diag : ∑ d ∈ (W n).filter (· ∈ E), (cross X X d)^2 ≤ 3 * vol n 93 := by
    have hsize : ((W n).filter (· ∈ E)).card ≤ 3 :=
      (card_le_card (show (W n).filter (· ∈ E) ⊆ E from fun _ h => (mem_filter.mp h).2)).trans he
    calc
      _ ≤ ∑ _d ∈ (W n).filter (· ∈ E), (n:ℝ)^2 := sum_le_sum fun d _ =>
        pow_le_pow_left₀ (cross_nn _ _ _) ((le_left X X d).trans hx) 2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, sq]
        refine mul_le_mul (by exact_mod_cast hsize) ?_ (by positivity) (by norm_num)
        refine (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)*n)
          (g.zim (show 93 ≤ 500 by decide))).trans_eq ?_
        simpa only [g.z0] using g.three 0 0 93
  have off : ∑ d ∈ (W n).filter (fun d => d ∉ E), (cross X X d)^2 ≤ vol n 93 := by
    calc
      _ ≤ ∑ d ∈ (W n).filter (fun d => d ∉ E), cross X X d * z n 47 := by
        refine sum_le_sum fun d h => ?_
        obtain ⟨hw,hn⟩ := mem_filter.mp h
        simp only [E, mem_insert, mem_singleton, not_or] at hn
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hb d hw hn.1 hn.2.1 hn.2.2) (cross_nn _ _ _)
      _ ≤ z n 23 * z n 23 * z n 47 := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((le_total X X _).trans
          (mul_le_mul hs hs (Nat.cast_nonneg _) (g.zp 23).le)) (g.zp 47).le
      _ = _ := g.three 23 23 47
  unfold eng cost
  rw [← sum_filter_add_sum_filter_not (W n) (· ∈ E)]
  refine (add_le_add diag off).trans ?_
  rw [← add_one_mul]
  exact (mul_le_mul_of_nonneg_right (show 3+1 ≤ T n by linarith only [g.big])
    (g.vp 93).le).trans (g.vstep (by decide))

theorem whole_bound : ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, Step n D →
    ∀ C : Finset ℕ, ready n C → ((noise n D C).card:ℝ) ≤ z n 29 →
    eng n (whole n D C) (whole n D C) ≤ vol n 86 ∧
    eng n (noise n D C) (B n) ≤ vol n 88 := by
  filter_upwards [room, sieve] with n g hs
  intro D hD C hc hnoise
  obtain ⟨hb, hcore, hm⟩ := hs
  obtain ⟨hm, _, hd, _⟩ := hm D hD.pos (by have := hD.hi; omega)
  have hn : fits n (noise n D C) := noiseFits hc
  constructor
  · have hnd : D ≤ hiB n := by have := hD.hi; unfold hiB; omega
    have hx (x : ℕ) (h : x ∈ move n D) : x + D ≤ n := by
      have hx' := (mem_Icc.mp (mem_filter.mp h).1).2
      have hu := (Nat.le_sub_iff_add_le hnd).mp hx'
      unfold hiB at hu
      omega
    have hfit : fits n (move n D) := fun x h => by have := hx x h; omega
    have hfit' : fits n ((move n D).image (· + D)) := by
      intro y hy
      obtain ⟨x, h, rfl⟩ := mem_image.mp hy
      exact hx x h
    unfold whole
    refine (gram3 hn (flipFits n _) (flipFits n _)).trans ?_
    rw [flipEng hfit, flipEng hfit', addEng]
    have h1 := noiseEng g hnoise
    have h2 := (moveEng g hm hd).trans (g.vm (show 87 ≤ 90 by decide))
    have h3 := (mul_le_mul_of_nonneg_right (show 300 ≤ T n by linarith only [g.big])
      (g.vp 87).le).trans (g.vstep (show 86 < 87 by decide))
    linarith only [h1, h2, h3]
  · refine rare g hn (bFits n) hnoise ?_ ?_
    · rw [core_card]
      exact hb.trans ((g.zm (Nat.zero_le _)).trans_eq g.z0)
    · intro d hw h
      rw [core_cross]
      exact hcore d hw h

end AsymG
