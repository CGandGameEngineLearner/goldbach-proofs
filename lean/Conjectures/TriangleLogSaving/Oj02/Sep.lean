import Conjectures.TriangleLogSaving.Oj02.SepTrio
import Conjectures.TriangleLogSaving.Oj02.SepCover
namespace OJ.Verify
open Finset
open scoped Classical

private theorem symmetric (u : Finset ℕ) (a b : ℕ) : sep u a b ↔ sep u b a := by
  unfold sep
  tauto

private theorem orient {x y : ℕ} {J es : List ℕ} {f : ℕ → Finset ℕ}
    (hf : fits f) (hx : x ∈ D) (_hy : y ∈ D)
    (hn : J.Nodup) (hi : ∀ i ∈ J, i ∈ N)
    (hs : ∀ i ∈ J, sep (row f i) x y)
    (h3 : level 2 (J.map (force x)) ||| (2^x ||| 2^y) = domain)
    (h4 : level (J.length / 2) (J.map possible) &&&
      (domain ^^^ ((2^x ||| 2^y) ||| unionWords (es.map fun u => 2^u))) = 0)
    (ha : ∀ u ∈ es, level 2 (J.map (avoid u)) ||| (2^x ||| 2^y) = domain)
    (z : ℕ) (hz : z ∈ D) (hxz : x ≠ z) (hyz : y ≠ z) :
    2 ≤ (N.filter fun i => sep (row f i) x y ∧ sep (row f i) x z).card ∧
      ∀ t ∈ D, t ≠ x → t ≠ y → t ≠ z →
        2 ≤ (N.filter fun i => sep (row f i) x y ∧ ¬ sep (row f i) z t).card := by
  constructor
  · exact lower_count (force x) hz J hn _
      (fun i h b => ⟨hi i h,hs i h,force_sep hf (hi i h) hx hz b⟩)
      (unmask hz hxz.symm hyz.symm h3)
  intro t ht htx hty _
  by_cases hze : z ∈ es
  · exact lower_count (avoid z) ht J hn _
      (fun i h b => ⟨hi i h,hs i h,avoid_sep hf (hi i h) hz ht b⟩)
      (unmask ht htx hty (ha z hze))
  by_cases hte : t ∈ es
  · exact lower_count (avoid t) hz J hn _
      (fun i h b => ⟨hi i h,hs i h,fun s => avoid_sep hf (hi i h) ht hz b ((symmetric _ _ _).mp s)⟩)
      (unmask hz hxz.symm hyz.symm (ha t hte))
  have h1 := small hf hz hxz.symm hyz.symm hze hi h4
  have h2 := small hf ht htx hty hte hi h4
  have hlen := avoid_length (row f) z t J
  let U := J.filter fun i => decide (z ∉ row f i ∧ t ∉ row f i)
  have hlo : 2 ≤ U.length := by dsimp only [U]; omega
  rw [← List.toFinset_card_of_nodup (hn.filter _)] at hlo
  apply hlo.trans
  apply card_le_card
  intro i h
  obtain ⟨hJ,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
  obtain ⟨a,b⟩ := of_decide_eq_true hb
  exact mem_filter.mpr ⟨hi i hJ,hs i hJ,fun e => a (e.mpr b)⟩

private theorem cert {x y : ℕ} (hx : x ∈ D) (hy : y < x) :
    ((good x).testBit y = true ∧ (good y).testBit x = true) ∨
      ∃ J es, check x y J es = true := by
  obtain ⟨w,hw⟩ := coverage x hx
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hw
  obtain ⟨he,hc⟩ := hw
  rcases hc y (List.mem_range.mpr hy) with hg|hd
  · exact .inl hg
  · obtain ⟨n,hn,hy'⟩ := (union_spec (x := y) w (fun n => 2^(n % 256))).mp hd
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hy'
    subst y
    have hc' := he n hn
    unfold explicitCheck at hc'
    exact .inr ⟨_,_,hc'⟩

end OJ.Verify

namespace OJ
open Finset Verify
open scoped Classical

theorem suff (f : ℕ → Finset ℕ) (hv : valid f) (ha : allowed f) : passes N (row f) := by
  have hf : fits f := ⟨hv,ha⟩
  intro x hx y hy z hz hxy hxz hyz
  rcases lt_or_gt_of_ne hxy with h|h
  · rcases cert hy h with ⟨h1,h2⟩|⟨J,es,hc'⟩
    · exact by_trios hf hx hy h2 h1 z hz hxz hyz
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc'
    obtain ⟨⟨⟨⟨⟨⟨ho,_⟩,hsep⟩,_⟩,h3⟩,h4⟩,hu⟩ := hc'
    obtain ⟨hn,hi⟩ := ordered ho
    rw [Nat.or_comm (2^y) (2^x)] at h3 h4
    simp only [Nat.or_comm (2^y) (2^x)] at hu
    exact orient hf hx hy hn hi
      (fun i hJ => (symmetric _ _ _).mp (force_sep hf (hi i hJ) hy hx (hsep i hJ)))
      h3 h4 hu z hz hxz hyz
  · rcases cert hx h with ⟨h1,h2⟩|⟨J,es,hc'⟩
    · exact by_trios hf hx hy h1 h2 z hz hxz hyz
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc'
    obtain ⟨⟨⟨⟨⟨⟨ho,_⟩,hsep⟩,h3⟩,_⟩,h4⟩,hu⟩ := hc'
    obtain ⟨hn,hi⟩ := ordered ho
    exact orient hf hx hy hn hi
      (fun i hJ => force_sep hf (hi i hJ) hx hy (hsep i hJ)) h3 h4 hu z hz hxz hyz

end OJ
